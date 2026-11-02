// Reuse the independently authored resident fixture and its word/owner layouts.
#define state_query original_order_query
#include "stock.cpp"
#undef state_query

using Items = std::span<const Item>;

static Word observe(Word hash, Items items) {
    hash = hash * 33 + items.size();
    if (items.empty()) return hash;
#if OWNER
    const auto &a = items.front(), &b = items.back();
    const bool equal = a.len == b.len && std::equal(a.data, a.data + a.len, b.data);
#else
    const bool equal = items.front() == items.back();
#endif
    return hash * 33 + equal;
}

template<std::size_t Width>
static Word windows(Items items, bool alternate) {
    Word hash = 7;
    if (items.size() < Width) return hash;
    std::size_t left = 0, right = items.size() - Width + 1;
    bool back = false;
    while (left < right) {
        const auto index = back ? --right : left++;
        hash = observe(hash, items.subspan(index, Width));
        back ^= alternate;
    }
    return hash;
}

template<std::size_t Width>
static Word chunks(Items items, bool reverse, bool alternate, bool exact) {
    const auto length = items.size(), remainder = length % Width;
    std::size_t left = 0, right = length / Width + (!exact && remainder != 0);
    bool back = false;
    Word hash = 7;
    while (left < right) {
        const auto index = back ? --right : left++;
        const auto offset = index * Width, count = std::min(Width, length - offset);
        hash = observe(hash, items.subspan(reverse ? length - offset - count : offset, count));
        back ^= alternate;
    }
    if (exact) hash = observe(hash, reverse ? items.first(remainder) : items.last(remainder));
    return hash;
}

extern "C" bool state_query(const Fixture *fixture, Word mode, Word *result) {
    const Items items(fixture->data);
    switch (mode) {
    case 0: *result = observe(7, items); break;
    case 1: *result = windows<1>(items, false); break;
    case 2: *result = windows<3>(items, false); break;
    case 3: *result = windows<8>(items, true); break;
    case 4: *result = chunks<1>(items, false, false, false); break;
    case 5: *result = chunks<3>(items, false, false, false); break;
    case 6: *result = chunks<8>(items, false, true, false); break;
    case 7: *result = chunks<3>(items, true, true, false); break;
    case 8: *result = chunks<3>(items, false, false, true); break;
    case 9: *result = chunks<8>(items, true, true, true); break;
    case 10: *result = chunks<SIZE_MAX>(items, false, false, true); break;
    case 11: *result = windows<SIZE_MAX>(items, false); break;
    default: return false;
    }
    return true;
}
