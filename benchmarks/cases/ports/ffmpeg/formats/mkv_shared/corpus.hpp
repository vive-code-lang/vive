#pragma once
#include <cstring>
#include "bench.hpp"
#include "packet.h"
#include <array>
#include <fstream>
#include <vector>

namespace mkv {
using Word = std::uint64_t;
struct AccessUnit {
    Word track, pts;
    std::vector<std::uint8_t> bytes;
};

inline Word read_word(std::istream &file) {
    std::array<std::uint8_t,4> bytes;
    file.read(reinterpret_cast<char *>(bytes.data()), bytes.size());
    bench::require(file.good(), "truncated packet field");
    return Word(bytes[0]) | Word(bytes[1]) << 8 | Word(bytes[2]) << 16 | Word(bytes[3]) << 24;
}

inline std::vector<AccessUnit> read_packets() {
    std::ifstream file("packets.bin", std::ios::binary);
    std::vector<AccessUnit> packets(read_word(file));
    for (auto &p : packets) {
        p.track = read_word(file);
        p.pts = read_word(file);
        p.bytes.resize(read_word(file));
        file.read(reinterpret_cast<char *>(p.bytes.data()), p.bytes.size());
        bench::require(file.good(), "truncated Matroska packet payload");
    }
    bench::require(file.peek() == std::char_traits<char>::eof(), "trailing Matroska packet data");
    return packets;
}

inline uint8_t *padded(const AccessUnit &packet) {
    auto *data = static_cast<uint8_t *>(mkv_memory(packet.bytes.size()+64));
    bench::require(data != nullptr, "cannot allocate padded packet");
    std::memcpy(data, packet.bytes.data(), packet.bytes.size());
    std::memset(data+packet.bytes.size(), 0, 64);
    return data;
}
}
