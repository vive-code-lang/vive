#include "identity_frames.hpp"
#include <cstring>

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using identity::Byte;
    using Kernel = bool (*)(const Byte *,std::size_t,const Byte *,std::size_t,
                            Byte *,std::size_t,Byte *,std::size_t);
    auto kernel = reinterpret_cast<Kernel>(symbol);
    constexpr std::array<Byte,16> ns{0xc9,0x4a,0xcb,0xfa,0xdd,0x53,0x40,0xd0,
                                      0x97,0xf3,0x29,0xce,0x16,0xc3,0x33,0xfc};
    auto rows = identity::read_frames<16>("seed.frames");
    std::ifstream oracle("sha1.outputs",std::ios::binary);
    std::array<Byte,92> context;
    std::array<Byte,20> digest;
    auto derive = [&](const auto &row) {
        require(kernel(ns.data(),ns.size(),row.input.data(),row.input.size(),context.data(),context.size(),
                       digest.data(),digest.size()), "stored UUID seed refused");
    };
    for (const auto &row : rows) {
        std::array<Byte,92> expected_context;
        std::array<Byte,20> expected_digest;
        oracle.read(reinterpret_cast<char *>(expected_context.data()),expected_context.size());
        oracle.read(reinterpret_cast<char *>(expected_digest.data()),expected_digest.size());
        derive(row);
        require(context == expected_context && digest == expected_digest,"incorrect SHA-1 context or UUID digest");
    }
    require(oracle.good() && oracle.peek() == EOF,"incomplete stored seed oracle");
    return measure(settings,[&](std::uint64_t) {
        std::uint64_t checksum = 0;
        for (const auto &row : rows) {
            derive(row);
            require(std::memcmp(digest.data(),row.expected.data(),row.expected.size()) == 0,
                    "stored UUID differs from its original constructor");
            checksum = checksum * 33 + digest[0];
        }
        return checksum;
    });
}
