#include "bench.hpp"
#include <array>
#include <fstream>
#include <numeric>
#include <vector>

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
using Kernel = bool (*)(const Byte *, std::size_t, Word, Byte *, std::size_t, Word *, Word *);
using Table = std::array<Byte, 256 * 4 + 1>;

struct Block {
    Word mode;
    std::vector<std::uint32_t> sizes;
    std::vector<Byte> wire;
};

std::uint32_t little32(const Byte *p) {
    return p[0] | (std::uint32_t{p[1]} << 8) | (std::uint32_t{p[2]} << 16) |
           (std::uint32_t{p[3]} << 24);
}

std::uint32_t read32(std::ifstream &tape) {
    std::array<Byte,4> data{};
    bench::require(bool(tape.read(reinterpret_cast<char *>(data.data()), data.size())),
                   "truncated Matroska tape header");
    return little32(data.data());
}

std::vector<Block> read_blocks(std::string_view shape) {
    std::ifstream tape("laces.bin", std::ios::binary);
    const auto rows = read32(tape);
    std::vector<Block> selected;
    for (unsigned i = 0; i < rows; ++i) {
        Block block;
        block.mode = read32(tape);
        const auto count = read32(tape), length = read32(tape);
        for (unsigned j = 0; j < count; ++j) block.sizes.push_back(read32(tape));
        block.wire.resize(length);
        bench::require(bool(tape.read(reinterpret_cast<char *>(block.wire.data()), length)),
                       "truncated Matroska tape payload");
        if ((shape == "xiph" && block.mode == 1) || (shape == "ebml" && block.mode == 3) ||
            (shape == "fixed" && block.mode == 2 && count == 4) ||
            (shape == "fixed256" && block.mode == 2 && count == 256))
            selected.push_back(std::move(block));
    }
    bench::require(!selected.empty(), "no blocks for requested Matroska shape");
    return selected;
}

void check_refusal(Kernel kernel, const Block &block, std::size_t length, std::size_t capacity) {
    Table table;
    table.fill(0xa5);
    Word offset = 0x1234, frames = 0x5678;
    bench::require(!kernel(block.wire.data(), length, block.mode, table.data(), capacity, &offset, &frames),
                   "invalid lace input or short output table accepted");
    bench::require(offset == 0x1234 && frames == 0x5678 &&
                   std::all_of(table.begin(), table.end(), [](Byte b){ return b == 0xa5; }),
                   "refused lace parse changed an output");
}

void check_block(Kernel kernel, const Block &block) {
    const auto count = block.sizes.size(), capacity = count * 4;
    const auto payload = std::accumulate(block.sizes.begin(), block.sizes.end(), Word{0});
    const auto header = block.wire.size() - payload;
    Table table;
    table.fill(0xa5);
    Word offset = ~Word{0}, frames = ~Word{0};
    bench::require(kernel(block.wire.data(), block.wire.size(), block.mode,
                          table.data(), capacity, &offset, &frames), "complete block refused");
    bench::require(offset == header && frames == count && table[capacity] == 0xa5,
                   "wrong lace offset, count or table extent");
    for (std::size_t i = 0; i < count; ++i)
        bench::require(little32(table.data() + 4*i) == block.sizes[i], "incorrect frame size");
    check_refusal(kernel, block, block.wire.size(), capacity - 1);
    check_refusal(kernel, block, block.mode == 2 ? block.wire.size() - 1 : header - 1, capacity);
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto kernel = reinterpret_cast<Kernel>(symbol);
    const auto blocks = read_blocks(settings.shape);
    for (const auto &block : blocks) check_block(kernel, block);

    // Also exercise adjacent two-byte signed differences of +65 and -66.
    Block signed_sizes{3, {2,67,1,3}, {3,0x82,0x60,0x40,0x5f,0xbd}};
    signed_sizes.wire.resize(6 + 73);
    check_block(kernel, signed_sizes);
    Block negative_size{3, {}, {3,0x84,0xc0,0x80}};
    negative_size.wire.resize(14);
    check_refusal(kernel, negative_size, negative_size.wire.size(), 16);

    Table table{};
    Word offset = 0, frames = 0;
    const auto first = settings.seed % blocks.size();
    return measure(settings, [&](Word i) {
        const auto &block = blocks[(first + i) % blocks.size()];
        const auto capacity = 4 * block.sizes.size();
        const bool ok = kernel(block.wire.data(), block.wire.size(), block.mode,
                               table.data(), capacity, &offset, &frames);
        return offset + frames + little32(table.data()) + little32(table.data() + capacity - 4) + ok;
    });
}
