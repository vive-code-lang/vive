// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "ranges.hpp"
#include <algorithm>
#include <cstring>
using namespace video;

extern "C" bool cpp_video_intra_square(byte *plane, size_t n, word origin, word stride,
                                        word depth, word side, word mode, word *count) {
    if (!admitted(write(plane,n),result(count)) || !(side == 4 || side == 16) ||
        mode > 6 || (side == 4 && mode == 3) || depth > 14 || !((1u << depth) & 0x5700))
        return false;
    const size_t unit = depth == 8 ? 1 : 2, width = side * unit;
    const bool negative = stride > INT64_MAX;
    const word pitch = negative ? 0 - stride : stride;
    if (pitch < width || pitch % unit || width > n || origin > n-width) return false;
    if (pitch > (negative ? origin : n-width-origin)/(side-1)) return false;
    const bool top = mode == 0 || mode == 2 || mode == 3 || mode == 5;
    const bool left = mode == 1 || mode == 2 || mode == 3 || mode == 4;
    if (top && pitch > (negative ? n-width-origin : origin)) return false;
    if (left && (origin < unit || (negative && pitch > (origin-unit)/(side-1)))) return false;
    if (mode == 3 && origin-stride < unit) return false;

    auto sample = [&](word at) { return plane[at] + (unit == 2 ? 256*plane[at+1] : 0); };
    auto store = [&](word at, int value) {
        plane[at] = value;
        if (unit == 2) plane[at+1] = value >> 8;
    };
    int dc = 0, hx = 0, vy = 0, intercept = 0;
    if (mode == 3) {
        for (int k = 1; k <= 8; ++k) {
            hx += k * (sample(origin-stride+(7+k)*unit) - sample(origin-stride+(7-k)*unit));
            vy += k * (sample(origin-unit+(7+k)*stride) - sample(origin-unit+(7-k)*stride));
        }
        hx = (5*hx+32)>>6;
        vy = (5*vy+32)>>6;
        intercept = 16*(sample(origin-stride+15*unit)+sample(origin-unit+15*stride)+1) - 7*(hx+vy);
    } else if (mode == 6) {
        dc = 1 << (depth-1);
    } else if (mode >= 2) {
        for (word k = 0; k < side; ++k) {
            if (top) dc += sample(origin-stride+k*unit);
            if (left) dc += sample(origin-unit+k*stride);
        }
        const int edges = side*(top+left);
        dc = (dc+edges/2)/edges;
    }
    for (word y = 0; y < side; ++y) {
        const word start = origin+y*stride;
        if (mode == 0) {
            std::memcpy(plane+start,plane+origin-stride,width);
        } else {
            const int fill = mode == 1 ? sample(start-unit) : dc;
            if (mode != 3 && unit == 1) {
                std::memset(plane+start,fill,width);
            } else {
                for (word x = 0; x < side; ++x) {
                    const int value = mode == 3 ? std::clamp((intercept+int(y)*vy+int(x)*hx)>>5,0,(1<<depth)-1) : fill;
                    store(start+x*unit,value);
                }
            }
        }
    }
    *count = side*side;
    return true;
}
