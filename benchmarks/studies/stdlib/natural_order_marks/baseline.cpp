#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <vector>

extern "C" void select_start();
extern "C" void select_stop();

using Ticket = std::array<std::uint64_t, 2>;
struct Release {
    std::vector<std::uint64_t>* dropped;
    void operator()(Ticket* ticket) const {
        assert((*ticket)[1] == ((*ticket)[0] ^ 90));
        dropped->push_back((*ticket)[0]);
        delete ticket;
    }
};
struct Resident {
    std::uint64_t rank, id;
    std::unique_ptr<Ticket, Release> ticket;
};
static std::uint64_t value(std::uint64_t n, std::uint64_t i, unsigned shape) {
    switch (shape) {
        case 0: return i;
        case 1: return n - i;
        case 2: return (i * 11939 + 17) % 23;
        case 3: return 1;
        case 4: return std::min(i, n - i);
    }
    std::abort();
}
int main(int argc, char** argv) {
    if (argc != 7) return 2;
    std::array<std::uint64_t, 6> fields;
    for (unsigned i = 0; i < fields.size(); ++i) fields[i] = std::strtoull(argv[i+1], nullptr, 10);
    auto [n, cut, side, shape, operation, rank] = fields;
    std::vector<std::uint64_t> dropped;
    std::vector<Resident> items;
    items.reserve(n);
    for (std::uint64_t i = 0; i < n; ++i) {
        auto id = i + 1;
        items.push_back({value(n, i, shape), id, {new Ticket{id, id ^ 90}, Release{&dropped}}});
    }
    bool valid = cut <= n && (operation != 7 || rank < (side ? n-cut : cut));
    if (valid) {
        auto first = items.begin() + (side ? cut : 0);
        auto last = items.begin() + (side ? n : cut);
        auto less = [](const Resident& a, const Resident& b) { return a.rank < b.rank; };
        select_start();
        if (operation == 5) std::stable_sort(first, last, less);
        else if (operation == 6) std::sort(first, last, less);
        else std::nth_element(first, first + rank, last, less);
        select_stop();
    }
    std::printf("%u", valid);
    for (const auto& item : items) std::printf(" %llu", static_cast<unsigned long long>(item.id));
    std::printf("\n");
    items.clear();
    std::sort(dropped.begin(), dropped.end());
    assert(dropped.size() == n);
    for (std::uint64_t i = 0; i < n; ++i) assert(dropped[i] == i+1);
}
