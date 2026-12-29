// Cross-check the bit file without searching. All odd starts below 10^10.
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>

static const uint64_t bound = UINT64_C(10000000000);
static unsigned char *answers;

int wins(uint64_t n) {
    if (!n || !(n & 1) || n >= bound) abort();
    uint64_t index = n / 2;
    return (answers[index / 8] >> (index % 8)) & 1;
}

uint64_t odd(uint64_t n) {
    while (!(n & 1)) n /= 2;
    return n;
}

int main(void) {
    size_t bytes = bound / 16;
    answers = malloc(bytes);
    if (!answers || fread(answers, 1, bytes, stdin) != bytes ||
        fgetc(stdin) != EOF || ferror(stdin)) return 2;
    if (wins(1)) return 1;
    uint64_t count = 0, both = 0, reduced = 0;
    for (uint64_t n = 3; n < bound; n += 2) {
        uint64_t a = odd(3*n-1), b = odd(3*n+1);
        int win = wins(n);
        count += win;
        if (a < bound && b < bound) {
            ++both;
            if (win != !(wins(a) && wins(b))) return 1;
        } else {
            // Exactly one child is below the bound. If it loses, n wins.
            if (!win && !wins(a < bound ? a : b)) return 1;
        }
    }
    for (uint64_t x = 1; 36*x+1 < bound; ++x) {
        if (wins(32*x+1) != wins(36*x+1)) return 1;
        if (wins(32*x-1) != wins(36*x-1)) return 1;
        reduced += 2;
    }
    printf("wins %" PRIu64 ", complete recurrences %" PRIu64 ", shortcuts %" PRIu64 "\n",
           count, both, reduced);
    free(answers);
    return 0;
}
