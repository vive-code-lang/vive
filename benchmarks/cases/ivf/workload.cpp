#include "bench.hpp"
#include <array>
#include <cstddef>
#include <cstdint>
#include <limits>

namespace {
using Kernel = bool (*)(const std::uint8_t *, std::size_t, std::uint64_t *, std::uint64_t *);

struct Packet {
    unsigned stream;
    unsigned position;
    std::uint32_t size;
    std::uint64_t pts;
};

constexpr std::uint64_t avio_pts = std::uint64_t{1} << 39;
constexpr std::array<Packet, 8> packets{{
    {0, 32, 664, 0}, {0, 708, 554, 1}, {0, 1274, 514, 2}, {0, 1800, 378, 3},
    {1, 32, 10, avio_pts + 1}, {1, 54, 10, avio_pts + 7},
    {2, 32, 13, avio_pts}, {2, 57, 14, avio_pts + 7},
}};
// Three ffprobe seek intervals, followed by the AVIO read and write fixtures.
constexpr std::array<unsigned, 16> sequence{0, 1, 2,  0, 1, 2, 0, 1,  0, 1, 2, 3,  4, 5,  6, 7};
constexpr unsigned alignments = 8;
struct Streams {
    alignas(64) std::array<std::uint8_t, 1812 + 63> seek;
    alignas(64) std::array<std::uint8_t, 76 + 63> read;
    alignas(64) std::array<std::uint8_t, 83 + 63> write;
};

template<class Word>
void write_le(std::uint8_t *dst, Word value) {
    for (std::size_t i = 0; i < sizeof(value); ++i) {
        dst[i] = static_cast<std::uint8_t>(value);
        value >>= 8;
    }
}

void check_fields(Kernel kernel, const std::uint8_t *header, std::size_t length,
                  std::uint64_t expected_size, std::uint64_t expected_pts) {
    std::uint64_t size = ~expected_size, pts = ~expected_pts;
    bench::require(kernel(header, length, &size, &pts), "complete IVF header refused");
    bench::require(size == expected_size && pts == expected_pts, "wrong IVF packet size or timestamp");
}

void check_boundaries(Kernel kernel) {
    // Literal bytes provide an endian oracle independent of the corpus encoder.
    constexpr std::array<std::uint8_t, 16> wide{
        0xef, 0xcd, 0xab, 0x89, 0x10, 0x32, 0x54, 0x76, 0x98, 0xba, 0xdc, 0xfe,
        0xaa, 0xbb, 0xcc, 0xdd
    };
    constexpr std::array<std::uint8_t, 12> oversized_payload{
        0xff, 0xff, 0xff, 0xff, 0x25, 0, 0, 0, 0x80, 0, 0, 0
    };
    constexpr std::array<std::uint8_t, 12> empty_payload{};
    check_fields(kernel, wide.data(), wide.size(), UINT32_C(0x89abcdef), UINT64_C(0xfedcba9876543210));
    check_fields(kernel, oversized_payload.data(), oversized_payload.size(), UINT32_MAX, avio_pts + 37);
    check_fields(kernel, empty_payload.data(), empty_payload.size(), 0, 0);

    constexpr std::array<std::uint64_t, 4> sentinels{
        UINT64_C(0x89abcdef01234567), UINT64_C(0x76543210fedcba98), 13, 37
    };
    auto words = sentinels;
    auto refused = [&](const std::uint8_t *data, std::size_t len, std::uint64_t *size, std::uint64_t *pts) {
        bench::require(!kernel(data, len, size, pts), "invalid IVF call accepted");
        bench::require(words == sentinels, "refused IVF call changed an output word");
    };
    for (std::size_t len = 0; len < 12; ++len) refused(wide.data(), len, &words[0], &words[1]);
    refused(nullptr, 12, &words[0], &words[1]);
    refused(wide.data(), 12, nullptr, &words[1]);
    refused(wide.data(), 12, &words[0], nullptr);
    refused(wide.data(), std::numeric_limits<std::size_t>::max(), &words[0], &words[1]);
    refused(wide.data(), 12, &words[0], &words[0]);
    const auto *shared = reinterpret_cast<const std::uint8_t *>(words.data());
    refused(shared + 4, 12, &words[0], &words[2]);
    refused(shared + 4, 12, &words[2], &words[0]);
    refused(shared, 17, &words[2], &words[3]);
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    require(settings.shape == "seek-and-avio", "unknown IVF workload");
    const auto kernel = reinterpret_cast<Kernel>(symbol);
    check_boundaries(kernel);

    std::array<Streams, alignments> buffers{};
    std::array<const std::uint8_t *, alignments * sequence.size()> headers{};
    for (unsigned bank = 0; bank < buffers.size(); ++bank) {
        auto &buffer = buffers[bank];
        const std::array<std::uint8_t *, 3> bases{buffer.seek.data(), buffer.read.data(), buffer.write.data()};
        const auto displacement = (settings.seed + bank) % 64;
        std::array<const std::uint8_t *, packets.size()> locations{};
        for (unsigned j = 0; j < packets.size(); ++j) {
            const auto &packet = packets[j];
            auto *header = bases[packet.stream] + displacement + packet.position;
            write_le(header, packet.size);
            write_le(header + 4, packet.pts);
            check_fields(kernel, header, 12, packet.size, packet.pts);
            locations[j] = header;
        }
        for (unsigned j = 0; j < sequence.size(); ++j)
            headers[bank * sequence.size() + j] = locations[sequence[j]];
    }

    std::uint64_t size = 0, pts = 0;
    return measure(settings, [&](std::uint64_t i) {
        const bool ok = kernel(headers[i % headers.size()], 12, &size, &pts);
        return size + 3 * pts + ok;
    });
}
