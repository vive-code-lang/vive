#define state_query directional_query
#include "historical.cpp"
#undef state_query

extern "C" bool state_query(const Fixture *fixture, Word mode, Word *result) {
    const auto data = std::span<const Item>(fixture->data);
    auto remaining = data;
    Word h = 7, calls = 0;
    const bool bounded = mode < 2 || mode >= 6;
    const Word limit = mode < 2 ? mode : bounded ? 4 : data.size()+1;
    bool back = mode == 4 || mode == 5 || mode == 7;
    for (Word i = 0; i < limit; ++i) {
        auto separator = [&](const Item& item) {
            bool hit = compare(item, data.front()) == 0 || (mode != 2 && (calls & 7) == 7);
            ++calls;
            return hit;
        };
        Word length = remaining.size();
        bool last = bounded && i+1 == limit;
        if (!last && back) {
            auto at = std::find_if(remaining.rbegin(), remaining.rend(), separator);
            last = at == remaining.rend();
            if (!last) { length = at-remaining.rbegin(); remaining = remaining.first(remaining.size()-length-1); }
        } else if (!last) {
            auto at = std::find_if(remaining.begin(), remaining.end(), separator);
            last = at == remaining.end();
            if (!last) { length = at-remaining.begin(); remaining = remaining.subspan(length+1); }
        }
        h = h*33 + length;
        if (last) break;
        back ^= mode == 5;
    }
    *result = h*33 + calls;
    return true;
}
