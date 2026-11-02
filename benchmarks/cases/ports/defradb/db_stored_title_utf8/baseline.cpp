#include <cstddef>
#include <cstdint>
#include <cstring>

extern "C" bool cpp_stored_title_utf8(const std::uint8_t *bytes, std::size_t size) {
    std::size_t index = 0;
    while (index < size) {
        const auto lead = bytes[index++];
        if (lead < 0x80) {
            while (size - index >= 32) {
                std::uint64_t words[4];
                std::memcpy(words, bytes + index, sizeof words);
                if ((words[0] | words[1] | words[2] | words[3]) & UINT64_C(0x8080808080808080)) break;
                index += sizeof words;
            }
            continue;
        }
        unsigned width;
        std::uint8_t minimum = 0x80, maximum = 0xbf;
        if (lead >= 0xc2 && lead <= 0xdf) {
            width = 1;
        } else if (lead >= 0xe0 && lead <= 0xef) {
            width = 2;
            if (lead == 0xe0) minimum = 0xa0;
            if (lead == 0xed) maximum = 0x9f;
        } else if (lead >= 0xf0 && lead <= 0xf4) {
            width = 3;
            if (lead == 0xf0) minimum = 0x90;
            if (lead == 0xf4) maximum = 0x8f;
        } else {
            return false;
        }
        if (width > size - index || bytes[index] < minimum || bytes[index] > maximum) return false;
        ++index;
        for (unsigned next = 1; next < width; ++next) {
            if ((bytes[index++] & 0xc0) != 0x80) return false;
        }
    }
    return true;
}
