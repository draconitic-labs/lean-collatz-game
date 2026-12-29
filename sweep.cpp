// Resolve odd starts in increasing order. Write one bit per answer, low bit first.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

using U = std::uint64_t;
using Byte = unsigned char;
constexpr Byte unknown = 0, win = 1, loss = 2;
constexpr U top = U{1} << 63;
constexpr Byte power[] = {1, 3, 9, 27, 81};
U limit, highest = 1, deep = 0;
U outside[1 << 21], visiting[1 << 14];
std::vector<Byte> table;

// Below the limit, store five trits per byte. No child is divisible by three.
// For odd n coprime to 3 the index n/3 runs through 0,1,2,... exactly once.
Byte lookup(U n) {
    if (n % 3 == 0) return unknown;
    return (table[n / 15] / power[(n / 3) % 5]) % 3;
}

void record(U n, Byte result) {
    if (n % 3 != 0) {
        assert(lookup(n) == unknown);
        table[n / 15] += result * power[(n / 3) % 5];
    }
}

Byte solve(U n, U depth) {
    // The cache above the limit stores the full key and one answer bit.
    U& slot = outside[(n * 11400714819323198485ULL) >> (64 - 21)];
    if (n >= limit) {
        if ((slot & ~top) == n) return (slot & top) ? win : loss;
    } else if (Byte v = lookup(n)) {
        return v;
    }
    if (depth >= 400 || n >= (U{1} << 62)) return unknown;
    U& active = visiting[(n >> 1) & 16383];
    const U saved = active;
    if (n == saved) return unknown;
    active = n;
    highest = std::max(highest, n);
    deep = std::max(deep, depth);

    // Exactly one numerator is divisible by four. The other has odd part
    // equal to the nearest odd integer to 3n/2.
    const U k = 3 * n;
    const U even = (n & 2) ? k - 1 : k + 1;
    Byte b = solve(even >> std::countr_zero(even), depth + 1);
    Byte result = win;
    if (b != loss) {
        Byte a = solve((k >> 1) | 1, depth + 1);
        if (a != loss) result = (a == win && b == win) ? loss : unknown;
    }
    active = saved;
    if (result != unknown) {
        if (n < limit) record(n, result);
        else slot = result == win ? n | top : n;
    }
    return result;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    limit = std::strtoull(argv[1], nullptr, 10);
    if (limit == 0 || limit > 10000000000ULL || limit % 16) return 2;
    table.resize(limit / 15 + 1);
    record(1, loss);
    U wins = 0;
    Byte out = 0;
    for (U n = 1; n < limit; n += 2) {
        Byte v = solve(n, 0);
        if (v == unknown) {
            std::fprintf(stderr, "Unresolved start %ju\n", std::uintmax_t(n));
            return 1;
        }
        if (v == win) {
            ++wins;
            out |= 1 << ((n / 2) % 8);
        }
        if (n % 16 == 15) {
            if (std::putchar(out) == EOF) return 1;
            out = 0;
        }
        if (n % 1000000000 == 999999999 || n + 2 >= limit) {
            std::fprintf(stderr, "through %ju wins %ju max_stack_depth %ju max_expanded %ju\n",
                std::uintmax_t(n), std::uintmax_t(wins), std::uintmax_t(deep), std::uintmax_t(highest));
        }
    }
    return std::fflush(stdout) == 0 ? 0 : 1;
}
