/* Mutant M4: Cross-allocation out-of-bounds heap write (caught by ASan + Lean BugInjection). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
int main(void) {
    uint8_t *a = (uint8_t *)malloc(8);
    if (!a) return 1;
    a[8] = 99; /* OOB beyond allocation size 8 */
    printf("%u\n", (unsigned)a[0]);
    free(a);
    return 0;
}
