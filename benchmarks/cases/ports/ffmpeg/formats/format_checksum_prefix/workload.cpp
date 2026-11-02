// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "packets.hpp"
#include <array>
#include <cstring>
#include <span>

namespace bench {
Sample exercise(void *symbol, const Settings &settings) {
    using Byte = std::uint8_t;
    using Word = std::uint64_t;
    using Format = bool (*)(Byte *, std::size_t, Word, Word, Word, Word, Word, Word *);
    const auto format = reinterpret_cast<Format>(symbol);
    const std::span<const Packet> rows = settings.shape == "video" ? std::span<const Packet>(video)
                                       : settings.shape == "audio" ? std::span<const Packet>(audio)
                                                                   : std::span<const Packet>(extrema);
    std::array<Byte, 144> bytes;
    Word written = 0;
    auto call = [&](const Packet &packet, std::size_t capacity) {
        return format(bytes.data(), capacity, packet.stream, packet.dts, packet.pts, packet.duration, packet.size, &written);
    };
    for (const auto &packet : rows) {
        bytes.fill(0xa5);
        require(call(packet,bytes.size()), "framehash packet prefix refused");
        require(written == packet.prefix.size() && std::memcmp(bytes.data(),packet.prefix.data(),written) == 0 &&
                bytes[written] == 0xa5, "framehash packet prefix differs from the original wire");
    }
    bytes.fill(0xa5);
    written = 991;
    require(!call(extrema[2],1) && written == 991 && bytes[0] == '-' && bytes[1] == 0xa5,
            "short decimal output did not retain the written sign");
    const auto start = settings.seed % rows.size();
    return measure(settings, [&](Word i) {
        const bool ok = call(rows[(start+i)%rows.size()],bytes.size());
        return written + 3*bytes[0] + bytes[written/2] + ok;
    });
}
}
