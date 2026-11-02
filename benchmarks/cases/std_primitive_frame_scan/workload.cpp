#include "bench.hpp"
#include <array>
#include <cstdint>
#include <vector>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Word = std::uint64_t;
    using Scan = bool (*)(const std::uint8_t *, std::size_t, Word *);
    auto scan = reinterpret_cast<Scan>(symbol);
    struct Packet { std::vector<std::uint8_t> bytes; Word expected; };
    std::vector<Packet> packets;
    Word state = settings.seed;
    auto random = [&] { state = state*6364136223846793005ULL + 1442695040888963407ULL; return state >> 32; };
    const bool mixed = settings.shape == "mixed";
    for (unsigned k = 0; k < (mixed ? 64 : 1); ++k) {
        const unsigned count = mixed ? 1+k/2 : settings.shape == "early" ? 8 : 64;
        const bool short_frame = mixed ? k%2 : settings.shape != "valid";
        Packet packet{{}, count};
        for (unsigned i = 0; i < count; ++i) {
            const auto start = packet.bytes.size();
            const auto width = !mixed && i%16 == 0 ? 128 + random()%128 : 1 + random()%31;
            packet.bytes.push_back(width);
            for (unsigned j = 0; j < width; ++j) packet.bytes.push_back(random());
            if (short_frame && i+1 == count) {
                packet.bytes.pop_back();
                packet.expected = ~static_cast<Word>(start);
            }
        }
        packets.push_back(std::move(packet));
    }
    Word answer = 0;
    for (auto &packet : packets)
        require(scan(packet.bytes.data(), packet.bytes.size(), &answer) && answer == packet.expected,
                "length-prefixed frame count/truncation offset");
    return measure(settings, [&](Word i) {
        const auto &packet = packets[i%packets.size()];
        scan(packet.bytes.data(), packet.bytes.size(), &answer);
        return answer;
    });
}
