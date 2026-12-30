/* Mutant M3: Use-after-free read (caught by ASan + Lean BugInjection). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    uint8_t *p = (uint8_t *)malloc(16);
    if (!p) return 1;
    p[0] = 77;
    free(p);
    volatile uint8_t x = p[0];
    printf("%u\n", (unsigned)x);
    return 0;
}
