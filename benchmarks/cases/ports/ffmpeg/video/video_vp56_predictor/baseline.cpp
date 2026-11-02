// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <cstring>

using video::byte;
using video::word;

static word coordinate(word center, byte offset) {
    return static_cast<word>(static_cast<std::int16_t>(center + static_cast<std::int8_t>(offset)));
}

static std::uint32_t little(std::uint32_t value) {
#if __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
    return __builtin_bswap32(value);
#else
    return value;
#endif
}

extern "C" bool cpp_video_vp56_predictor(
    const byte *grid, std::size_t grid_size, const byte *offsets, std::size_t offset_size,
    const byte *owners, std::size_t owner_size, word width, word height, word row, word column,
    word reference, word stride, word type_at, word vector_at, word owner_stride, word prior_rank,
    byte *candidates, std::size_t capacity, word *first_rank, word *context) {
    if (!video::admitted(video::Span(grid, grid_size, false), video::Span(offsets, offset_size, false),
                         video::Span(owners, owner_size, false), video::Span(candidates, capacity, true),
                         video::Span(first_rank, sizeof(word), true), video::Span(context, sizeof(word), true)))
        return false;
    std::uint32_t first = 0, second = 0;
    word selected_rank = prior_rank;
    for (word rank = 0; rank < 12; ++rank) {
        const auto index = 2 * rank;
        if (index >= offset_size) return false;
        const word x = coordinate(column, offsets[index]);
        if (x >= width) continue;
        if (index + 1 >= offset_size) return false;
        const word y = coordinate(row, offsets[index + 1]);
        if (y >= height) continue;
        const word block = (y * width + x) * stride;
        if (block + type_at >= grid_size) return false;
        const word owner = grid[block + type_at] * owner_stride;
        if (owner >= owner_size) return false;
        if (owners[owner] != reference) continue;
        const word at = block + vector_at;
        if (at > grid_size || grid_size - at < 4) return false;
        std::uint32_t motion;
        std::memcpy(&motion, grid + at, 4);
        motion = little(motion);
        if (!motion || motion == first) continue;
        if (first) { second = motion; break; }
        first = motion;
        selected_rank = rank;
    }
    if (capacity < 4) return false;
    auto bytes = little(first);
    std::memcpy(candidates, &bytes, 4);
    if (capacity < 8) return false;
    bytes = little(second);
    std::memcpy(candidates + 4, &bytes, 4);
    *first_rank = selected_rank;
    *context = second ? 0 : first ? 2 : 1;
    return true;
}
