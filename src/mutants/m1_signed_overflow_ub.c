/* Mutant M1: C11 signed integer overflow UB (caught by UBSan + Lean BugInjection). */
#include <stdint.h>
#include <stdio.h>
int main(void) {
    volatile int32_t a = INT32_MAX;
    volatile int32_t b = 1;
    int32_t c = a + b;
    printf("%d\n", c);
    return 0;
}
