// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "byte_abi.hpp"
#include <cstring>
#include <optional>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
struct View {
    const Byte *data;
    std::size_t size;
    std::optional<Word> word(std::size_t at) const {
        if (at > size || size - at < 8) return {};
        Word value;
        std::memcpy(&value,data + at,8);
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
        value = __builtin_bswap64(value);
#endif
        return value;
    }
};

struct Field { bool covered = false, eligible = false, equality = false, membership = false, range = false; };
std::optional<Field> conditions(View view, Word field, bool eligibility) {
    Field found;
    for (std::size_t at = 0; at < view.size; at += 10) {
        const auto name = view.word(at);
        if (!name) return {};
        if (*name != field) continue;
        if (view.size - at < 9) return {};
        const Byte op = view.data[at+8];
        found.covered = true;
        if (eligibility && op > 0 && op < 13) {
            if (view.size - at < 10) return {};
            const Byte wrapper = view.data[at+9];
            if (wrapper == 0 || wrapper == 19 || wrapper == 20) { found.eligible = true; break; }
        } else if (!eligibility && op == 1) {
            if (view.size - at < 10) return {};
            found.equality |= view.data[at+9] != 21;
        } else {
            found.membership |= op == 7;
            found.range |= op >= 3 && op <= 6;
        }
    }
    return found;
}

std::optional<std::uint32_t> shape(View fields, View filters, bool unique, Word &wide) {
    if (!fields.size) return 0;
    auto first = fields.word(0);
    if (!first) return {};
    auto use = conditions(filters,*first,true);
    if (!use) return {};
    if (!use->eligible) return 0;
    std::uint32_t score = unique ? 3 : 0;
    for (std::size_t at = 0; at < fields.size; at += 8) {
        auto id = fields.word(at);
        if (!id) return {};
        auto f = conditions(filters,*id,false);
        if (!f) return {};
        if (!f->covered) break;
        const auto position = static_cast<std::uint32_t>(at/8);
        wide |= position == 11;
        score += 10u - position + 5*f->equality + 4*f->membership + 3*f->range;
    }
    return score;
}
}

extern "C" bool cpp_db_rank(const Byte *records, std::size_t len, const Byte *filters,
                            std::size_t n, Word *selected, Word *wide_result) {
    using namespace byte_abi;
    if (!with_result(records,len,selected) || !with_result(records,len,wide_result) ||
        !with_result(filters,n,selected) || !with_result(filters,n,wide_result) ||
        !disjoint(selected,8,wide_result,8)) return false;
    const View indexes{records,len};
    Word ordinal = 0, by_shape = 0, by_count = 0, best_count = 0, wide = 0;
    std::uint32_t best_shape = 0, count_shape = 0;
    bool missing = false;
    for (std::size_t at = 0; at < len; ++ordinal) {
        if (len-at < 17) return false;
        const Byte flags = records[at];
        const Word count = *indexes.word(at+1), width = *indexes.word(at+9);
        at += 17;
        if (width > len-at) return false;
        const View fields{records+at,static_cast<std::size_t>(width)};
        at += width;
        if (flags & 2) continue;
        auto score = shape(fields,{filters,n},flags & 1,wide);
        if (!score) return false;
        if (!*score) continue;
        if (*score > best_shape) { best_shape = *score; by_shape = ordinal+1; }
        if (!(flags & 4)) missing = true;
        else if (!by_count || count < best_count || (count == best_count && *score > count_shape)) {
            by_count = ordinal+1; best_count = count; count_shape = *score;
        }
    }
    *selected = missing ? by_shape : by_count;
    *wide_result = wide;
    return true;
}
