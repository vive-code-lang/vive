#pragma once
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <unordered_map>
#include <utility>

struct Owner {
    std::unique_ptr<std::uint64_t[]> data;
    std::size_t size;
    explicit Owner(std::uint64_t tag) : data(new std::uint64_t[2]{tag, tag ^ 90}), size(2) {}
};
static_assert(sizeof(Owner) == 16 && alignof(Owner) == 8);
static_assert(sizeof(std::uint64_t) == 8 && alignof(std::uint64_t) == 8);
static std::uint64_t tag(std::uint64_t value) { return value; }
static std::uint64_t tag(const Owner& value) { return value.data[0]; }
static std::uint64_t mix(std::uint64_t h) {
    h = (h ^ (h >> 30)) * UINT64_C(13787848793156543929);
    h = (h ^ (h >> 27)) * UINT64_C(10723151780598845931);
    return h ^ (h >> 31);
}
static std::uint64_t fold(std::uint64_t h, std::uint64_t word) { return (h ^ word) * UINT64_C(1099511628211); }
struct Hash {
    std::size_t operator()(std::uint64_t value) const noexcept {
        return mix(fold(UINT64_C(14695981039346656037), value));
    }
    std::size_t operator()(const Owner& value) const noexcept {
        auto h = fold(UINT64_C(14695981039346656037), value.size);
        for (std::size_t i=0; i<value.size; ++i) h = fold(h, value.data[i]);
        return mix(h);
    }
};
struct Equal {
    bool operator()(std::uint64_t a, std::uint64_t b) const noexcept { return a==b; }
    bool operator()(const Owner& a, const Owner& b) const noexcept {
        return a.size==b.size && std::equal(a.data.get(), a.data.get()+a.size, b.data.get());
    }
};
#ifdef OWNED
using Item = Owner;
#else
using Item = std::uint64_t;
#endif
using Map = std::unordered_map<Item,Item,Hash,Equal>;
