#include "views.hpp"
#include <algorithm>
#include <limits>
using namespace format;
extern "C" bool cpp_format_pcm_packet(Word align,Word bits,Word rate,Word channels,Word declared,Word *size) {
    if (!admit(out(size)) || !align || align>INT32_MAX) return false;
    Word bitrate=declared;
    if (bits && bits<=INT32_MAX && rate && rate<=INT32_MAX && channels && channels<=INT32_MAX &&
        rate*channels<Word(INT64_MAX)/bits) bitrate=bits*rate*channels;
    Word samples=std::max(Word(1),4096/align);
    if (bitrate && bitrate<=INT64_MAX) {
        samples=std::clamp(bitrate/80/align,Word(1),Word(INT32_MAX)/align);
        samples=Word(1)<<(63-__builtin_clzll(samples));
    }
    *size=samples*align;
    return true;
}
