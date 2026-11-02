// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include <array>
#include <cstdint>
#include <fstream>
#include <string>
#include <vector>

using Byte = std::uint8_t;
using Word = std::uint64_t;
using Function = bool (*)(const Byte *, std::size_t, const Byte *, std::size_t,
                          const Byte *, std::size_t, Word, Word, Word, Word, Word,
                          Word, Word, Word, Word, Word, Byte *, std::size_t, Word *, Word *);

struct Call {
    Word width, height, row, column, reference, previous, rank, context;
    std::uint32_t first, second;
    std::vector<Byte> grid;
};

static void write32(Byte *at, std::uint32_t value) {
    for (unsigned i = 0; i < 4; ++i) at[i] = static_cast<Byte>(value >> (8*i));
}

static std::uint32_t read32(const Byte *at) {
    std::uint32_t value = 0;
    for (unsigned i = 0; i < 4; ++i) value |= std::uint32_t(at[i]) << (8*i);
    return value;
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    const auto run = reinterpret_cast<Function>(symbol);
    std::ifstream input("vp56-vectors.tsv");
    std::string label;
    Word stride, type_at, vector_at, owner_stride;
    require(bool(input >> label >> stride >> type_at >> vector_at >> owner_stride) && label == "layout",
            "missing VP56 macroblock layout");
    std::array<int, 24> displacement{};
    std::array<Byte, 24> offsets{};
    for (std::size_t i = 0; i < offsets.size(); ++i) {
        input >> displacement[i];
        offsets[i] = static_cast<Byte>(displacement[i]);
    }
    std::vector<Byte> owners(10 * owner_stride);
    for (int kind = 0; kind < 10; ++kind) {
        int owner;
        input >> owner;
        owners[kind * owner_stride] = static_cast<Byte>(owner);
    }
    std::array<std::vector<Call>, 2> cohorts;
    while (input >> label) {
        Call call{};
        input >> call.width >> call.height >> call.row >> call.column >> call.reference
              >> call.previous >> call.rank >> call.context >> call.first >> call.second;
        call.grid.resize(call.width * call.height * stride, 0);
        for (int rank = 0; rank < 12; ++rank) {
            int kind;
            std::uint32_t motion;
            input >> kind >> motion;
            if (kind < 0) continue;
            const Word x = call.column + displacement[2 * rank];
            const Word y = call.row + displacement[2 * rank + 1];
            auto block = call.grid.data() + (y * call.width + x) * stride;
            block[type_at] = static_cast<Byte>(kind);
            write32(block + vector_at, motion);
        }
        require(bool(input) && (call.reference == 1 || call.reference == 2), "incomplete captured VP56 call");
        cohorts[call.reference - 1].push_back(std::move(call));
    }
    require(cohorts[0].size() == 64 && cohorts[1].size() == 64, "incomplete VP56 reference cohorts");

    auto invoke = [&](const Call &call, std::size_t grid_size, std::size_t offset_size,
                      std::size_t owner_size, Byte *out, std::size_t capacity, Word &rank, Word &context) {
        return run(call.grid.data(), grid_size, offsets.data(), offset_size, owners.data(), owner_size,
                   call.width, call.height, call.row, call.column, call.reference, stride, type_at,
                   vector_at, owner_stride, call.previous, out, capacity, &rank, &context);
    };
    for (const auto &cohort : cohorts) for (const Call &call : cohort) {
        std::array<Byte, 12> out;
        out.fill(0xa5);
        Word rank = UINT64_MAX, context = UINT64_MAX;
        require(invoke(call, call.grid.size(), offsets.size(), owners.size(), out.data()+2, 8, rank, context),
                "captured VP56 search refused");
        require(rank == call.rank && context == call.context && read32(out.data()+2) == call.first &&
                read32(out.data()+6) == call.second && out[0] == 0xa5 && out[1] == 0xa5 &&
                out[10] == 0xa5 && out[11] == 0xa5, "VP56 native rank, context, vectors or guards differ");
        out.fill(0xa5);
        rank = context = UINT64_MAX;
        require(!invoke(call, call.grid.size(), offsets.size(), owners.size(), out.data()+2, 7, rank, context)
                && read32(out.data()+2) == call.first && read32(out.data()+6) == 0xa5a5a5a5 &&
                rank == UINT64_MAX && context == UINT64_MAX, "VP56 short destination prefix differs");
        out.fill(0xa5);
        require(!invoke(call, call.grid.size(), 0, owners.size(), out.data()+2, 8, rank, context) &&
                read32(out.data()+2) == 0xa5a5a5a5 && read32(out.data()+6) == 0xa5a5a5a5,
                "VP56 short offset table changed the result");
    }
    const Call *interior = nullptr;
    for (const Call &call : cohorts[0]) if (call.row > 0) { interior = &call; break; }
    require(interior != nullptr, "VP56 corpus needs an interior neighbor");
    std::array<Byte, 8> refused;
    refused.fill(0xa5);
    Word refused_rank = UINT64_MAX, refused_context = UINT64_MAX;
    require(!invoke(*interior, 0, offsets.size(), owners.size(), refused.data(), refused.size(),
                    refused_rank, refused_context), "VP56 short macroblock grid accepted");
    require(!invoke(*interior, interior->grid.size(), offsets.size(), 0, refused.data(), refused.size(),
                    refused_rank, refused_context), "VP56 short owner table accepted");
    require(read32(refused.data()) == 0xa5a5a5a5 && read32(refused.data()+4) == 0xa5a5a5a5 &&
            refused_rank == UINT64_MAX && refused_context == UINT64_MAX, "VP56 input refusal changed outputs");
    Call overlapping = *interior;
    require(!invoke(overlapping, overlapping.grid.size(), offsets.size(), owners.size(),
                    overlapping.grid.data(), 8, refused_rank, refused_context) && overlapping.grid == interior->grid,
            "VP56 overlapping candidates changed the macroblock grid");
    const auto &cohort = cohorts[settings.shape == "golden" ? 1 : 0];
    std::array<Byte, 8> output;
    Word rank, context;
    return measure(settings, [&](Word iteration) {
        const Call &call = cohort[(iteration + settings.seed) % cohort.size()];
        bool ok = invoke(call, call.grid.size(), offsets.size(), owners.size(), output.data(), output.size(), rank, context);
        return ok ? rank + context + read32(output.data()) + read32(output.data()+4) : UINT64_MAX;
    });
}
