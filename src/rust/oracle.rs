use std::io::{self, BufRead};

fn main() {
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let mut words = line.split_whitespace();
        let mut next = || words.next().unwrap();
        let x: i32 = next().parse().unwrap();
        let y: i32 = next().parse().unwrap();
        let d: usize = next().parse().unwrap();
        let s: usize = next().parse().unwrap();
        let n: usize = next().parse().unwrap();
        let split = next() == "1";
        let mut bytes: Vec<u8> = words.map(|w| w.parse().unwrap()).collect();
        assert_eq!(bytes.len(), 64);
        let (a, b) = bytes.split_at_mut(32);
        if split {
            b[d..d+n].copy_from_slice(&a[s..s+n]);
        } else {
            a.copy_within(s..s+n, d);
        }
        let mut result = x.checked_add(y).map_or_else(|| "-".to_owned(), |v| v.to_string());
        for v in bytes {
            result.push_str(&format!(" {v}"));
        }
        println!("{result}");
    }
}
