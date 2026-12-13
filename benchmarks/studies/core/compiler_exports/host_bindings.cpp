// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#define VIVE_CPP_SPANS
#include "package.h"
#include "corpus.hpp"
#include <array>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <numeric>
#include <span>
#include <string_view>
#include <utility>
#include <vector>

using Site = vive::bound_call<&vive_accumulate>;
using Cells = std::array<vv_obj_Counter, OBJECTS + VIEWS>;

struct Input {
    std::array<vv_obj_Counter *, OBJECTS> objects;
    std::array<std::span<std::byte>, VIEWS> views;

    bool bind(Site &site) const {
        return [&]<size_t... I, size_t... J>(std::index_sequence<I...>, std::index_sequence<J...>) {
            return vive::borrowed::bind(site, objects[I]..., views[J]...);
        }(std::make_index_sequence<OBJECTS>(), std::make_index_sequence<VIEWS>());
    }
};

static void prepare(Input &row, Cells &cells, uint64_t seed, std::string_view layout) {
    std::array<size_t, OBJECTS + VIEWS> positions;
    std::iota(positions.begin(), positions.end(), 0);
    if (layout != "ordered") bench::shuffle_corpus(positions, seed);
    for (size_t i = 0; i < OBJECTS; ++i) row.objects[i] = &cells[positions[i]];
    for (size_t i = 0; i < VIEWS; ++i) {
        size_t pos = positions[OBJECTS + i];
        if (layout == "empty" || (layout == "sparse" && pos % 2)) continue;
        auto bytes = std::as_writable_bytes(std::span(&cells[pos], 1));
        row.views[i] = bytes.first(1 + pos % bytes.size());
    }
}

static void check(Site &site, const Input &row, Cells &cells) {
    for (size_t i = 0; i < cells.size(); ++i) cells[i].field_value = i + 1;
    auto expected = cells;
    expected[row.objects[0] - cells.data()].field_value += row.objects[1]->field_value;
    if (!row.bind(site) || !site()) std::abort();
    Input alias = row;
    alias.objects[1] = alias.objects[0];
    if (alias.bind(site) || site()) std::abort();
    for (size_t i = 0; i < cells.size(); ++i)
        if (cells[i].field_value != expected[i].field_value) std::abort();
}

static uint64_t now() {
    timespec t;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t)) std::abort();
    return uint64_t(t.tv_sec) * 1000000000 + t.tv_nsec;
}

int main(int, char **argv) {
    uint64_t seed = std::strtoull(argv[1], nullptr, 10);
    size_t calls = std::strtoull(argv[2], nullptr, 10);
    for (std::string_view name : {"ordered", "repeat", "change", "sparse", "empty"}) {
        bool sparse = name == "sparse" || name == "empty";
        if (sparse && !VIEWS) continue;
        Cells cells;
        Site site;
        std::vector<Input> rows(sparse || name == "change" ? 256 : 1);
        for (size_t i = 0; i < rows.size(); ++i) {
            prepare(rows[i], cells, seed + i, name);
            check(site, rows[i], cells);
        }
        auto run = [&](size_t n) {
            size_t accepted = 0;
            for (size_t i = 0; i < n; ++i) accepted += rows[i & (rows.size() - 1)].bind(site);
            return accepted;
        };
        if (run(256) != 256) std::abort();
        auto start = now();
        auto accepted = run(calls);
        auto elapsed = now() - start;
        if (accepted != calls) std::abort();
        std::printf("%s %llu\n", name.data(), static_cast<unsigned long long>(elapsed));
    }
}
