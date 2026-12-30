/* Mutant M2: Naive forward byte-copy on overlapping dst > src corrupts payload. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
static void buggy_forward_move(uint8_t *dst, const uint8_t *src, size_t n) {
    for (size_t i = 0; i < n; ++i) dst[i] = src[i];
}
int main(void) {
    uint8_t b[8] = {10, 20, 30, 40, 50, 60, 70, 80};
    buggy_forward_move(b + 2, b, 5);
    const uint8_t expected[8] = {10, 20, 10, 20, 30, 40, 50, 80};
    if (memcmp(b, expected, 8) != 0) {
        fprintf(stderr, "OVERLAP_CORRUPTION_DETECTED\n");
        return 2;
    }
    return 0;
}
