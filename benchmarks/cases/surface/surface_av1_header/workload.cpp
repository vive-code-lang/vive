#include "bench.hpp"

#include <array>
#include <fstream>
#include <vector>

using Word = std::uint64_t;
using Byte = std::uint8_t;
using Header = bool (*)(const Byte *, std::size_t, Word *, Word *, Word *, Word *);

struct Row {
    std::vector<Byte> input;
    std::array<Word, 4> expected;
};

static std::uint32_t read_word(std::istream &tape) {
    std::array<Byte, 4> bytes;
    tape.read(reinterpret_cast<char *>(bytes.data()), bytes.size());
    bench::require(tape.good(), "truncated AV1 tape word");
    return std::uint32_t(bytes[0]) | (std::uint32_t(bytes[1]) << 8) |
           (std::uint32_t(bytes[2]) << 16) | (std::uint32_t(bytes[3]) << 24);
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    auto header = reinterpret_cast<Header>(symbol);
    std::ifstream tape("headers.bin", std::ios::binary);
    std::vector<Row> rows(read_word(tape));
    for (auto &row : rows) {
        row.input.resize(read_word(tape));
        for (Word &value : row.expected) value = read_word(tape);
        if (!row.expected[0]) row.expected.fill(0);
        tape.read(reinterpret_cast<char *>(row.input.data()), row.input.size());
        require(tape.good(), "truncated AV1 header");
        std::array<Word, 4> out{};
        require(header(row.input.data(), row.input.size(), &out[0], &out[1], &out[2], &out[3]),
                "valid AV1 host call refused");
        require(out == row.expected, "AV1 literal header fields differ");
    }
    require(!rows.empty() && tape.peek() == std::char_traits<char>::eof(), "unexpected AV1 tape extent");
    const auto start = settings.seed % rows.size();
    return measure(settings, [&](Word call) {
        const Row &row = rows[(start + call) % rows.size()];
        std::array<Word, 4> out;
        const bool ok = header(row.input.data(), row.input.size(), &out[0], &out[1], &out[2], &out[3]);
        return Word(ok) + out[0] + out[1] + out[2] + out[3];
    });
}
