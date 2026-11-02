// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Period-aware control from the original grid relation study.
#include <algorithm>
#include <cstdint>

using Word = std::uint64_t;

struct Grid {
    Word first, width, rows, pitch;
};

static bool extent(const Grid& grid, Word& end) {
    if (grid.pitch >> 63 || (grid.rows > 1 && grid.width > grid.pitch)) return false;
    using Wide = unsigned __int128;
    const Wide finish = Wide(grid.first) + Wide(grid.rows - 1) * grid.pitch + grid.width;
    if (finish > UINT64_MAX) return false;
    end = static_cast<Word>(finish);
    return true;
}

// With an integer pitch ratio, every sparse row has the same phase on the
// dense grid. Only adjacent dense rows at the first eligible sparse row matter.
static bool periodic_overlap(Grid dense, Grid sparse) {
    Word sparse_index = 0;
    if (sparse.first + sparse.width <= dense.first) {
        if (sparse.rows == 1) return false;
        sparse_index = (dense.first - (sparse.first + sparse.width)) / sparse.pitch + 1;
        if (sparse_index >= sparse.rows) return false;
    }
    const Word first = sparse.first + sparse_index * sparse.pitch;
    const Word limit = first + sparse.width;
    if (dense.rows == 1) return dense.first < limit && first < dense.first + dense.width;
    const Word dense_index = first < dense.first ? 0
        : std::min((first - dense.first) / dense.pitch, dense.rows - 1);
    const Word row = dense.first + dense_index * dense.pitch;
    if (row < limit && first < row + dense.width) return true;
    return dense_index + 1 < dense.rows && row + dense.pitch < limit;
}

static Word relation(Word left, Word width, Word rows, Word pitch,
                     Word right, Word right_width, Word right_rows, Word right_pitch) {
    if (!width || !right_width || !rows || !right_rows) return 0;
    Grid a{left, width, rows, pitch};
    Grid b{right, right_width, right_rows, right_pitch};
    Word a_end, b_end;
    if (!extent(a, a_end) || !extent(b, b_end)) return 3;
    if (a_end <= right || b_end <= left) return 0;
    if (rows == 1 || right_rows == 1) {
        if (right_rows == 1) std::swap(a, b);
        return periodic_overlap(a, b) ? 2 : 1;
    }
    if (pitch > right_pitch) std::swap(a, b);
    if (b.pitch % a.pitch == 0) return periodic_overlap(a, b) ? 2 : 1;
    for (;;) {
        if (left <= right) {
            if (left + width > right) return 2;
            if (--rows == 0) return 1;
            left += pitch;
        } else {
            if (right + right_width > left) return 2;
            if (--right_rows == 0) return 1;
            right += right_pitch;
        }
    }
}

extern "C" bool cpp_opt_stride_relation(Word left, Word width, Word rows, Word pitch,
                                        Word right, Word right_width, Word right_rows,
                                        Word right_pitch, Word* result) {
    const Word kind = relation(left, width, rows, pitch, right, right_width, right_rows, right_pitch);
    if (kind == 3 || !result) return false;
    *result = kind;
    return true;
}
