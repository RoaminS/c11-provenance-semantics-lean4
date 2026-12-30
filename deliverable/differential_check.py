"""Cross-check valid moves and sums. Reject unrelated sanitizer or process failures."""
from pathlib import Path
import itertools
import os
import random
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
C = ROOT / "src/c11"
SEED = 20261230
LO, HI = -(2**31), 2**31 - 1
FLAGS = ["clang", "-std=c11", "-Wall", "-Wextra", "-Werror", "-O1",
         "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
         "-fno-omit-frame-pointer"]
ENV = dict(os.environ, ASAN_OPTIONS="halt_on_error=1:detect_leaks=0",
           UBSAN_OPTIONS="halt_on_error=1")

def vectors():
    r = random.Random(SEED)
    edges = [LO, LO+1, -1, 0, 1, HI-1, HI]
    # Exhaust every valid pair of offsets for each size in a 32-byte object.
    for n in range(33):
        for d, s in itertools.product(range(33-n), repeat=2):
            yield r.choice(edges), r.choice(edges), d, s, n, 0, list(r.randbytes(64))
    for k in range(1024):
        n = r.randrange(33)
        x, y = r.randint(LO, HI), r.randint(LO, HI)
        yield x, y, r.randrange(33-n), r.randrange(33-n), n, k % 2, list(r.randbytes(64))

def render(v):
    x, y, d, s, n, split, data = v
    raw = " ".join(map(str, [x, y, d, s, n, split, *data]))
    out = data.copy()
    start = d + 32*split
    out[start:start+n] = data[s:s+n]
    value = str(x+y) if LO <= x+y <= HI else "-"
    return raw, value + " " + " ".join(map(str, out))

def lean_rows():
    """Require the same concrete propositions in the imported witness module."""
    path = next((p for p in [ROOT / "C11Provenance/NonVacuity.lean", ROOT / "lean_project/C11Provenance/NonVacuity.lean"] if p.exists()), ROOT / "C11Provenance/NonVacuity.lean")
    source = "".join(path.read_text(encoding="utf-8").split())
    def mem(data):
        cells = lambda xs: ",".join(f".byte{x}" for x in xs)
        return f"⟨2,[⟨0,true,[{cells(data[:3])}]⟩,⟨1,true,[{cells(data[32:35])}]⟩]⟩"
    data = [10, 20, 30] + [0]*29 + [40, 50, 60] + [0]*29
    assert "defexampleMem:Mem:=" + mem(data) in source
    for d, s, split, x, y, statement in [
        (1, 0, 0, HI, 0, "checkedAddI32I32_MAX0=.ok(someI32_MAX)"),
        (0, 1, 0, HI, 1, "checkedAddI32I32_MAX1=.oknone"),
        (0, 0, 1, LO, -1, "checkedAddI32I32_MIN(-1)=.oknone"),
    ]:
        row, expected = render((x, y, d, s, 2, split, data))
        result = list(map(int, expected.split()[1:]))
        move = f"c11MemmoveexampleMem⟨{split},{d}⟩⟨0,{s}⟩2=.ok"
        assert move + mem(result) in source.split("theoremselected_moves:")[1]
        assert statement in source.split("theoremadd_witness:")[1]
        yield row, expected

def run(exe, payload=""):
    return subprocess.run([exe], input=payload, env=ENV, capture_output=True,
                          text=True, timeout=60, cwd=exe.parent)

def mutants(td):
    tests = [
        ("m1_signed_overflow_ub.c", "runtime error: signed integer overflow"),
        ("m2_memcpy_overlap_ub.c", "OVERLAP_CORRUPTION_DETECTED"),
        ("m3_use_after_free.c", "AddressSanitizer: heap-use-after-free"),
        ("m4_cross_alloc_provenance.c", "AddressSanitizer: heap-buffer-overflow"),
    ]
    caught = 0
    for name, signature in tests:
        exe = td / name[:-2]
        subprocess.run(["clang", "-std=c11", "-O0", "-Wall", "-Wextra", "-Werror",
                        "-fsanitize=undefined" if name.startswith("m1") else "-fsanitize=address",
                        "-fno-sanitize-recover=all", ROOT / "src/mutants" / name, "-o", exe],
                       check=True)
        p = run(exe)
        assert p.returncode != 0 and signature in p.stderr, (name, p.returncode, p.stderr)
        if name.startswith("m2"):
            assert p.returncode == 2 and p.stderr.strip() == signature
        caught += 1
        print(name, signature)
    assert caught == 4

def main():
    if not __debug__:
        raise SystemExit("Assertions required")
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        td = Path(folder)
        obj = td / "primitives.o"
        subprocess.run([*FLAGS, "-ffreestanding", "-c", C / "c11_primitives.c",
                        "-o", obj], check=True)
        for driver in ("vectors", "test_driver"):
            subprocess.run([*FLAGS, C / (driver + ".c"), obj, "-o", td / driver], check=True)
        p = run(td / "test_driver")
        assert p.returncode == 0 and not p.stderr and p.stdout.strip() == "VC01_C11_DRIVER_PASS", p
        subprocess.run(["rustc", "--edition=2021", "-O", "-Dwarnings",
                        ROOT / "src/rust/oracle.rs", "-o", td / "oracle"], check=True)
        rows, expected = zip(*itertools.chain(lean_rows(), map(render, vectors())))
        payload = "\n".join(rows) + "\n"
        for binary in ("vectors", "oracle"):
            p = run(td / binary, payload)
            assert p.returncode == 0 and not p.stderr, (binary, p.returncode, p.stderr)
            actual = p.stdout.splitlines()
            assert len(actual) == len(expected) == 13556
            checked = 0
            for i, (got, want) in enumerate(zip(actual, expected)):
                assert got == want, (binary, i, rows[i], got, want)
                checked += 1
            assert checked >= 500
            print(binary, checked, "sums and complete buffer pairs matched, seed", SEED)
        mutants(td)
        print("PASS C11 / Rust / Python and 4/4 mutants")

if __name__ == "__main__":
    main()
