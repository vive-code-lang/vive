#include <bit>
#include <cstdint>
#include <cstring>
#include <vector>

using Word = std::uint64_t;

template<class T, class Bits>
static bool extend(const std::uint8_t *input, std::size_t bytes, std::uint8_t *out, std::size_t room,
                   Word n, Word cap, Word first, Word end, Word *result) {
    std::vector<T> values;
    values.reserve(cap);
    if (n > cap || n > bytes / 8) return false;
    for (Word i = 0; i < n; ++i) {
        Word bits = 0;
        for (unsigned j = 0; j < 8; ++j) bits |= Word(input[8 * i + j]) << (8 * j);
        if (bits != static_cast<Bits>(bits)) return false;
        values.push_back(std::bit_cast<T>(static_cast<Bits>(bits)));
    }
    const bool fits = first <= end && end <= n && end - first <= cap - n;
    if (fits && first != end) {
        values.resize(n + end - first);
        std::memcpy(values.data() + n, values.data() + first, (end - first) * sizeof(T));
    }
    for (auto i = values.size(); i > 0; --i) {
        if (i > room / 8) return false;
        const Word bits = std::bit_cast<Bits>(values[i - 1]);
        for (unsigned j = 0; j < 8; ++j) out[8 * (i - 1) + j] = static_cast<std::uint8_t>(bits >> (8 * j));
    }
    *result = (values.size() << 1) | fits;
    return true;
}

extern "C" bool cpp_std_vector_scalar_bits(const std::uint8_t *input, std::size_t bytes,
                                           std::uint8_t *out, std::size_t room, Word kind, Word n, Word cap,
                                           Word first, Word end, Word *result) {
    if (kind == 0) return extend<Word, Word>(input, bytes, out, room, n, cap, first, end, result);
    if (kind == 1) return extend<float, std::uint32_t>(input, bytes, out, room, n, cap, first, end, result);
    return extend<double, Word>(input, bytes, out, room, n, cap, first, end, result);
}
