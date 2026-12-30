/* Text vectors: two signed decimal operands, offsets, mode, then 64 bytes. */
#include "c11_primitives.h"
#include <inttypes.h>
#include <stdio.h>

int main(void) {
    int32_t x, y;
    size_t dst, src, n;
    unsigned split;
    while (scanf("%" SCNd32 " %" SCNd32 " %zu %zu %zu %u",
                 &x, &y, &dst, &src, &n, &split) == 6) {
        uint8_t a[32], b[32];
        if (n > 32 || src > 32 - n || dst > 32 - n || split > 1) return 2;
        for (size_t i = 0; i < 64; ++i) {
            unsigned k;
            if (scanf("%u", &k) != 1 || k > 255) return 3;
            if (i < 32) a[i] = (uint8_t)k;
            else b[i-32] = (uint8_t)k;
        }
        int32_t out = 17;
        bool ok = vc_checked_add_i32(x, y, &out);
        if ((!ok && out != 17) || vc_checked_add_i32(x, y, NULL)) return 4;
        vc_safe_memmove((split ? b : a) + dst, a + src, n);
        if (ok) printf("%" PRId32, out);
        else printf("-");
        for (size_t i = 0; i < 32; ++i) printf(" %u", (unsigned)a[i]);
        for (size_t i = 0; i < 32; ++i) printf(" %u", (unsigned)b[i]);
        putchar('\n');
    }
    return feof(stdin) ? 0 : 5;
}
