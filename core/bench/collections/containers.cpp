#include <cstdint>
#include <deque>
#include <unordered_map>
#include <vector>

using word = std::uint64_t;

static word vector_work(word n, bool reserve) {
    std::vector<word> v;
    if (reserve) v.reserve(n);
    word state = 17, digest = 0, pos = 0;
    for (word i = 0; i < n; ++i) {
        state = state * 1664525 + 1013904223;
        v.push_back(state);
    }
    for (word i = 0; i < n; ++i) {
        pos = (5 * pos + 1) & (n - 1);
        digest = 33 * digest + v.at(pos);
    }
    while (!v.empty()) {
        digest = 33 * digest + v.back();
        v.pop_back();
    }
    return digest;
}

extern "C" word run_vector(word n) { return vector_work(n, false); }
extern "C" word run_vector_reserved(word n) { return vector_work(n, true); }

extern "C" word run_deque(word n) {
    std::deque<word> q;
    word state = 17, digest = 0;
    for (word i = 0; i < n; ++i) {
        state = state * 1664525 + 1013904223;
        q.push_back(state);
    }
    for (word i = 0; i < n / 2; ++i) {
        digest = 33 * digest + q.front();
        q.pop_front();
    }
    for (word i = 0; i < n; ++i) {
        state = state * 1664525 + 1013904223;
        q.push_front(state);
    }
    while (!q.empty()) {
        digest = 33 * digest + q.back();
        q.pop_back();
    }
    return digest;
}

struct Mix {
    word operator()(word x) const noexcept {
        x = (x ^ (x >> 30)) * 13787848793156543929ull;
        x = (x ^ (x >> 27)) * 10723151780598845931ull;
        return x ^ (x >> 31);
    }
};

static word map_work(word n, bool reserve) {
    constexpr word stride = 11400714819323198485ull;
    std::unordered_map<word, word, Mix> m;
    if (reserve) m.reserve(n);
    word digest = 0, pos = 0;
    for (word i = 0; i < n; ++i) {
        word key = i * stride;
        m.emplace(key, key + 11);
    }
    for (word i = 0; i < n; ++i) {
        pos = (5 * pos + 1) & (n - 1);
        word key = pos * stride, value = m.at(key);
        digest = 33 * digest + value;
        m.insert_or_assign(key, value ^ 255);
    }
    for (word i = 0; i < n; ++i) {
        auto found = m.find(i * stride);
        digest = 33 * digest + found->second;
        m.erase(found);
    }
    return digest;
}

extern "C" word run_map(word n) { return map_work(n, false); }
extern "C" word run_map_reserved(word n) { return map_work(n, true); }
