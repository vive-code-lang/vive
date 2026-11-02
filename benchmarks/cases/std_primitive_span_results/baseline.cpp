// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "span_admission.hpp"
using namespace span_abi;
extern "C" bool cpp_std_primitive_span_results(const std::uint8_t *src,std::size_t s,std::uint8_t *dst,
    std::size_t d,Word channels,Word rate,Word,Word max_block,Word *pcm,Word *consumed) {
    if (!admits(std::array{Range{src,s}},std::array{Range{dst,d},Range{pcm,8},Range{consumed,8}})) return false;
    if (d) {
        if (channels>UINT8_MAX) return false;
        *dst=static_cast<std::uint8_t>(channels);
    }
    if (rate<=1) return false;
    *pcm=0x100000001; *consumed=max_block+0x200000002;
    return true;
}
