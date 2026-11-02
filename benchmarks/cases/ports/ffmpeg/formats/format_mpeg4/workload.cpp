#include "corpus.hpp"
#include "fate_packets.hpp"
using namespace format;
using Kernel = bool (*)(const Byte *, std::size_t, Word *, Word *, Word *);

bench::Sample bench::exercise(void *symbol, const Settings &s) {
    auto kernel = reinterpret_cast<Kernel>(symbol);
    auto scan = [&](const auto &f, const auto &o) {
        return kernel(f.bytes.data(), f.bytes.size(), o[0], o[1], o[2]);
    };
    if (s.shape == "fate") return parse(s, mpeg4_fixture::original_packets(), scan);
    std::vector<Frame<3>> frames;
    // A+B and B+C+A are the registered client's saved-frame replacement cases.
    for (unsigned count : {1, 2, 3}) {
        std::vector<Byte> packet;
        for (unsigned i = 0; i < count; ++i) {
            packet.insert(packet.end(), {0, 0, 1, 0xb6});
            packet.insert(packet.end(), 6, std::array<Byte,3>{41,83,119}[i]);
        }
        frames.push_back({packet, {packet.size(), count, count > 1 ? 10 : packet.size()}});
    }
    for (unsigned offset : {0, 1, 9, 253, 254, 255, 256}) {
        std::vector<Byte> packet{0,0,1,0xb2};
        packet.insert(packet.end(), offset, 'U');
        packet.insert(packet.end(), {'p',0,'e','n','d'});
        frames.push_back({packet, {offset < 255 ? 4 + offset : packet.size(), 0, packet.size()}});
    }
    frames.push_back({{0,0,1,0xb2,'p',0,0,0,1,0xb2,'a','b','c','p',0}, {13,0,15}});
    return parse(s, frames, scan);
}
