#include <cstddef>
#include <cstdint>
#include <new>
#include <variant>
#include <vector>

struct One { uint64_t value; };
struct Two { uint64_t a, b; };
using Row = std::variant<One, Two>;

extern "C" std::size_t cpp_layout() { return sizeof(Row); }

extern "C" bool cpp_table(uint64_t n, uint64_t x, uint64_t mode, uint64_t *out) {
    std::vector<Row> rows;
    if (n > rows.max_size()) return false;
    try {
        rows.reserve(n);
    } catch (const std::bad_alloc &) {
        return false;
    }
    for (uint64_t i = 0; i < n; ++i) {
        x = x * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
        uint64_t arm = mode == 0 ? 0 : mode == 1 ? i & 1 : x >> 63;
        if (arm == 0) rows.emplace_back(One{x});
        else rows.emplace_back(Two{x, x ^ i});
    }
    uint64_t digest = UINT64_C(14695981039346656037);
    while (!rows.empty()) {
        const Row &row = rows.back();
        uint64_t value;
        if (const auto *one = std::get_if<One>(&row)) value = one->value;
        else {
            const auto &two = std::get<Two>(row);
            value = two.a + two.b * 3;
        }
        digest = (digest ^ value) * UINT64_C(1099511628211);
        rows.pop_back();
    }
    *out = digest;
    return true;
}

