#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <string>

using Word = std::uint64_t;
extern "C" bool text_meter(Word, Word);
extern "C" bool cpp_range_append(const std::uint8_t *, std::size_t, std::uint8_t *, std::size_t,
                                Word, Word, Word, Word, Word, Word, Word *);

static void push_scalar(std::string &dest, Word scalar) {
    if (scalar < 0x80) {
        dest.push_back(static_cast<char>(scalar));
        return;
    }
    std::array<char, 4> bytes;
    const unsigned width = scalar < 0x800 ? 2 : scalar < 0x10000 ? 3 : 4;
    for (unsigned i = width - 1; i > 0; --i) {
        bytes[i] = static_cast<char>(0x80 | (scalar & 0x3f));
        scalar >>= 6;
    }
    const unsigned lead = width == 2 ? 0xc0 : width == 3 ? 0xe0 : 0xf0;
    bytes[0] = static_cast<char>(lead | scalar);
    dest.append(bytes.data(), width);
}

extern "C" bool vive_mutation(const std::uint8_t *data, std::size_t n, std::uint8_t *out,
                              std::size_t room, Word capacity, Word prefix, Word first,
                              Word stop, Word op, Word argument, Word *result) {
    if (op == 0)
        return cpp_range_append(data, n, out, room, capacity, prefix, first, stop, op, argument, result);
    std::string dest;
    dest.reserve(capacity);
    dest.append(prefix, 'A');
    text_meter(1, 0);
    if (op == 1)
        push_scalar(dest, argument);
    else
        dest.reserve(dest.size() + argument);
    const Word sample = 33 * dest.size() + dest.capacity();
    text_meter(0, sample);
    std::memcpy(out, dest.data(), dest.size());
    *result = sample;
    return true;
}
