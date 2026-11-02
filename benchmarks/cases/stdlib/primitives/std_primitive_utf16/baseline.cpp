#include <unicode/utf16.h>
#include <unicode/utf8.h>
#include <cstdint>
#include <string>

extern "C" bool cpp_std_primitive_utf16(std::uint64_t n, std::uint64_t shape,
                                        std::uint64_t mode, std::uint64_t *result) {
    std::u16string input;
    input.reserve(n);
    for (std::size_t i = 0; i < n; ++i) {
        const auto base = shape == 0 ? 32 : shape == 1 ? 2048 :
            shape == 2 ? (i % 2 ? 56320 : 55296) : (i + 1 == n ? 55296 : 32);
        input.push_back(static_cast<char16_t>(base + i % 64));
    }
    std::string utf8;
    for (std::size_t pos = 0; pos < n;) {
        UChar32 scalar;
        U16_NEXT(input.data(), pos, n, scalar);
        if (U_IS_SURROGATE(scalar)) {
            if (mode == 0) { *result = 17; return true; }
            scalar = 0xfffd;
        }
        std::uint8_t bytes[4];
        unsigned count = 0;
        U8_APPEND_UNSAFE(bytes, count, scalar);
        utf8.append(reinterpret_cast<const char *>(bytes), count);
    }
    std::uint64_t hash = 1;
    if (mode == 2) {
        for (std::size_t pos = 0; pos < utf8.size();) {
            UChar32 scalar;
            U8_NEXT_UNSAFE(utf8.data(), pos, scalar);
            if (scalar < 0x10000) hash = 33 * hash + scalar;
            else {
                hash = 33 * hash + U16_LEAD(scalar);
                hash = 33 * hash + U16_TRAIL(scalar);
            }
        }
    } else {
        for (unsigned char byte : utf8) hash = 33 * hash + byte;
    }
    *result = hash;
    return true;
}
