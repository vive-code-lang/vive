// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "parent_block.hpp"
#include <array>
#include <cstring>

namespace {
using Byte = std::uint8_t;
using U32 = std::uint32_t;
using U64 = std::uint64_t;
using Hash = bool (*)(const Byte *, std::size_t, Byte *, std::size_t, Byte *, std::size_t);
using Context = std::array<Byte, 106>;
using Digest = std::array<Byte, 34>;
constexpr auto parent_digest = "bcc1556c51ddf0df56bf5ac6a57fef11520fa78b2010541833c7508eac814bbc";

Byte hex(char c) { return c >= 'a' ? c - 'a' + 10 : c - '0'; }
void put_be(Byte *p, U64 n, int width) {
    for (int i = width - 1; i >= 0; --i) { p[i] = static_cast<Byte>(n); n >>= 8; }
}
U32 rotate(U32 x, unsigned n) { return (x >> n) | (x << (32 - n)); }

void check(Hash hash, const Byte *data, std::size_t len, const char *expected_digest) {
    Context ctx, expected_ctx;
    Digest digest, expected;
    ctx.fill(0xcd); digest.fill(0xdb);
    expected_ctx = ctx; expected = digest;
    for (unsigned i = 0; i < 32; ++i)
        expected[i] = expected_ctx[i] = (hex(expected_digest[2*i]) << 4) | hex(expected_digest[2*i+1]);
    put_be(expected_ctx.data() + 32, len, 8);
    // The final compression leaves schedule words 48..63 in the 64-byte pending buffer.
    std::array<Byte,64> padded{};
    const auto tail = len % 64;
    if (tail < 56) {
        if (tail) std::copy_n(data + len - tail, tail, padded.begin());
        padded[tail] = 0x80;
    }
    put_be(padded.data() + 56, 8 * U64(len), 8);
    std::array<U32,64> w{};
    for (unsigned i = 0; i < 16; ++i)
        for (unsigned j = 0; j < 4; ++j) w[i] = (w[i] << 8) | padded[4*i+j];
    for (unsigned i = 16; i < 64; ++i) {
        const U32 a = w[i-15], b = w[i-2];
        w[i] = w[i-16] + (rotate(a,7)^rotate(a,18)^(a>>3)) + w[i-7] + (rotate(b,17)^rotate(b,19)^(b>>10));
    }
    for (unsigned i = 0; i < 16; ++i) put_be(expected_ctx.data()+40+4*i,w[48+i],4);
    bench::require(hash(data,len,ctx.data(),ctx.size(),digest.data(),digest.size()) &&
                   ctx == expected_ctx && digest == expected, "incorrect digest, final context or suffix");
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    require(settings.shape == "canonical-parent", "unknown block hash fixture");
    const auto hash = reinterpret_cast<Hash>(symbol);
    auto data = parent_block;
    check(hash, data.data(), data.size(), parent_digest);
    require(data == parent_block, "hash changed the borrowed parent block");
    check(hash, nullptr, 0, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    std::array<Byte,120> a;
    a.fill('a');
    check(hash, a.data(), 55, "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318");
    check(hash, a.data(), 56, "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a");
    check(hash, a.data(), 64, "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb");
    check(hash, a.data(), 120, "2f3d335432c70b580af0e8e1b3674a7c020d683aa5f73aaaedfdc55af904c21c");
    Context ctx{};
    Digest digest{};
    const auto original_ctx = ctx;
    const auto original_digest = digest;
    require(!hash(a.data(), 5, ctx.data(), 103, digest.data(), 32) &&
            !hash(nullptr, 5, ctx.data(), 104, digest.data(), 32) &&
            !hash(ctx.data(), 1, ctx.data(), 104, digest.data(), 32) &&
            !hash(a.data(), 5, ctx.data(), 104, ctx.data() + 103, 1) &&
            !hash(digest.data(), 1, ctx.data(), 104, digest.data(), 32) &&
            ctx == original_ctx && digest == original_digest, "invalid block hash spans changed outputs");
    require(!hash(a.data(), 5, ctx.data(), 104, digest.data(), 31) && digest == original_digest &&
            ctx[39] == 5 && std::equal(a.begin(),a.begin()+5,ctx.begin()+40),
            "short digest lost the update or published bytes");
    return measure(settings, [&](U64 i) {
        const bool ok = hash(data.data(),data.size(),ctx.data(),104,digest.data(),32);
        return U64(digest[i % 32]) + ok;
    });
}
