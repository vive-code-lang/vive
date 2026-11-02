#include "bench.hpp"
#include <array>
#include <fstream>
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t;
    using Word = std::uint64_t;
    using Transform = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Byte *, std::size_t,
                               Word, Word, Word, Word, Word);
    auto transform = reinterpret_cast<Transform>(symbol);
    std::ifstream tape(std::string(settings.shape) + ".bin", std::ios::binary);
    std::array<Word, 9> header{};
    tape.read(reinterpret_cast<char *>(header.data()), sizeof header);
    const auto [s, d, t, start, output, marks, limit, cap, accepted] = header;
    std::vector<Byte> source(s + 16, 0x9d), destination(d + 16, 0xab), tags(t + 16, 0xab), golden(d + t);
    tape.read(reinterpret_cast<char *>(source.data() + 8), s);
    tape.read(reinterpret_cast<char *>(golden.data()), golden.size());
    require(tape.good() && tape.peek() == std::ifstream::traits_type::eof(), "incomplete mixed-endian page tape");
    auto call = [&]() {
        return transform(source.data() + 8, s, destination.data() + 8, d, tags.data() + 8, t,
                         start, output, marks, limit, cap);
    };
    auto verify = [&]() {
        require(std::equal(golden.begin(), golden.begin() + d, destination.begin() + 8), "wrong destination prefix");
        require(std::equal(golden.begin() + d, golden.end(), tags.begin() + 8), "wrong marker prefix");
        for (std::size_t i = 0; i != 8; ++i) {
            require(source[i] == 0x9d && source[s + 8 + i] == 0x9d && destination[i] == 0xab &&
                    destination[d + 8 + i] == 0xab && tags[i] == 0xab && tags[t + 8 + i] == 0xab, "page guard changed");
        }
    };
    require(call() == static_cast<bool>(accepted), "wrong page outcome");
    verify();
    auto result = measure(settings, [&](Word) { return static_cast<Word>(call()); });
    verify();
    return result;
}
