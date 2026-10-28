#include <algorithm>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>
#include <type_traits>
#include <utility>
#include <vector>

using Word = std::uint64_t;

#if OWNER
struct Item {
    Word *data;
    std::size_t len;

    explicit Item(Word value) : data(new Word[2]{value, value ^ 90}), len(2) {}
    Item(Item &&other) noexcept : data(std::exchange(other.data, nullptr)), len(other.len) {}
    ~Item() { delete[] data; }
};

static_assert(std::is_standard_layout_v<Item> && sizeof(Item) == 2 * sizeof(Word));
static_assert(offsetof(Item, data) == 0 && offsetof(Item, len) == sizeof(Word));

static Item make_item(Word value) {
    return Item(value);
}

static std::strong_ordering compare(const Item &a, const Item &b) {
    return std::lexicographical_compare_three_way(a.data, a.data + a.len,
        b.data, b.data + b.len, std::compare_three_way{});
}
#else
using Item = Word;
static Word make_item(Word value) { return value; }
static std::strong_ordering compare(Word a, Word b) { return a <=> b; }
#endif

struct Fixture { std::vector<Item> data; };

extern "C" Fixture *state_make(Word n, Word mode) {
    (void)mode;
    auto fixture = std::make_unique<Fixture>();
    fixture->data.reserve(n);
    for (Word i = 0; i < n; ++i) fixture->data.push_back(make_item(i * 33 + 7));
    return fixture.release();
}

static Word digest(Word h, const Item &item, const Item &pivot) {
    const auto order = compare(item, pivot);
    return h * 33 + (order < 0 ? 0 : order == 0 ? 1 : 2);
}

extern "C" bool state_query(const Fixture *fixture, Word mode, Word *result) {
    auto remains = std::span<const Item>(fixture->data);
    Word h = 7;
    if (remains.empty()) { *result = h; return true; }
    const auto &pivot = remains[remains.size() / 2];
    if (mode == 0) { *result = digest(h, remains.front(), pivot); return true; }
    if (mode > 3) return false;
    bool back = mode == 2;
    while (!remains.empty()) {
        const auto &item = back ? remains.back() : remains.front();
        remains = back ? remains.first(remains.size() - 1) : remains.subspan(1);
        h = digest(h, item, pivot);
        back ^= mode == 3;
    }
    *result = h;
    return true;
}

extern "C" void state_drop(Fixture *fixture) { delete fixture; }
