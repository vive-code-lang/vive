// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "view.hpp"

struct Layout { std::uint8_t channels, stride; };
static constexpr Layout formats[] = {
    {}, {1,1}, {1,2}, {1,4}, {}, {2,2}, {2,4}, {2,8},
    {}, {3,3}, {3,6}, {3,12}, {}, {4,4}, {4,8}, {4,16}
};

extern "C" bool cpp_pixel_format(std::uint64_t tag, std::uint64_t *channels, std::uint64_t *stride) {
    if (!opt::admitted(channels, sizeof *channels, stride)) return false;
    auto row = formats[tag >= 0x80 && tag < 0x90 ? tag - 0x80 : 0];
    *channels = row.channels;
    *stride = row.stride;
    return true;
}
