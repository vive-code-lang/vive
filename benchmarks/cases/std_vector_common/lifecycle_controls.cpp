#include <algorithm>
#include <array>
#include <cstdint>
#include <iterator>
#include <memory>
#include <utility>
#include <vector>

namespace {
using Word = std::uint64_t;
using Pair = std::array<Word, 2>;
using Owner = std::unique_ptr<Pair>;
Word scalar(Word value) { return value; }
Owner owner(Word value) { return std::make_unique<Pair>(Pair{value, value ^ 90}); }
Word tag(Word value) { return value; }
Word tag(const Owner &value) { return (*value)[0]; }
Word value_at(Word i) { return i * UINT64_C(2654435761) + 97; }
void mix(Word &digest, Word value) { digest = digest * 33 + value; }

template<class T>
void pop_all(std::vector<T> &items, Word &digest) {
    while (!items.empty()) {
        mix(digest, tag(items.back()));
        items.pop_back();
    }
}

template<class T>
void observe_back(std::vector<T> &items, Word &digest) {
    if (items.empty()) return;
    T last = std::move(items.back());
    items.pop_back();
    mix(digest, tag(last));
    items.push_back(std::move(last));
}

template<class Make>
Word transfer(Word n, Word mode, Make make) {
    const bool paired = mode <= 2;
    const Word a = paired ? n / 2 : (mode >= 7 ? n - n / 4 : n);
    const Word b = paired ? n - a : 0;
    std::vector<decltype(make(0))> values, donor;
    values.reserve(mode == 6 ? 0 : (mode == 2 || mode >= 7 ? a : n));
    donor.reserve(b);
    for (Word i = 0; i < a; ++i) values.push_back(make(value_at(i)));
    for (Word i = a; i < a + b; ++i) donor.push_back(make(value_at(i)));
    if (mode == 1 || mode == 2) {
        values.insert(values.end(), std::make_move_iterator(donor.begin()), std::make_move_iterator(donor.end()));
        donor.clear();
    } else if (mode >= 3 && mode <= 5) {
        auto cut = values.begin() + (mode == 3 ? n / 2 : (mode == 4 ? 0 : n));
        donor.insert(donor.end(), std::make_move_iterator(cut), std::make_move_iterator(values.end()));
        values.erase(cut, values.end());
    } else if (mode == 7 || mode == 8) {
        values.reserve(mode == 7 ? std::max<Word>(n, 2 * values.capacity()) : n);
        for (Word i = a; i < n; ++i) values.push_back(make(value_at(i)));
    }
    Word digest = 7;
    mix(digest, donor.size());
    pop_all(donor, digest);
    mix(digest, values.size());
    pop_all(values, digest);
    return digest;
}

template<class Make>
Word drain(Word n, Word mode, Make make) {
    std::vector<decltype(make(0))> values;
    values.reserve(n);
    for (Word i = 0; i < n; ++i) values.push_back(make(value_at(i)));
    Word digest = 7;
    mix(digest, values.size());
    observe_back(values, digest);
    // The registered geometries all drain the middle half.
    const Word first = n / 4, end = n - n / 4;
    Word front = first, back = end;
    for (Word step = 0;; ++step) {
        mix(digest, back - front);
        if (front == back || mode == 11 || (mode == 10 && step == 1)) break;
        auto item = std::move(values[mode == 3 && (step & 1) ? --back : front++]);
        mix(digest, tag(item));
    }
    values.erase(values.begin() + first, values.begin() + end);
    mix(digest, values.size());
    pop_all(values, digest);
    return digest;
}

template<class Make>
Word truncate(Word n, Word mode, Make make) {
    std::vector<decltype(make(0))> values;
    values.reserve(n);
    const Word rounds = mode == 2 ? 1 : 4;
    Word digest = 7;
    for (Word epoch = 0; epoch <= rounds; ++epoch) {
        for (Word i = values.size(); i < n; ++i) values.push_back(make(value_at(epoch * 65537 + i)));
        mix(digest, values.size());
        observe_back(values, digest);
        if (epoch != rounds) {
            if (mode == 3) values.clear();
            else values.erase(values.begin() + n / 2, values.end());
            mix(digest, values.size());
        }
    }
    pop_all(values, digest);
    return digest;
}
} // namespace

extern "C" bool run_transfer_word(Word n, Word mode, Word *out) { *out = transfer(n, mode, scalar); return true; }
extern "C" bool run_transfer_owner(Word n, Word mode, Word *out) { *out = transfer(n, mode, owner); return true; }
extern "C" bool run_drain_word(Word n, Word mode, Word *out) { *out = drain(n, mode, scalar); return true; }
extern "C" bool run_drain_owner(Word n, Word mode, Word *out) { *out = drain(n, mode, owner); return true; }
extern "C" bool run_cut_word(Word n, Word mode, Word *out) { *out = truncate(n, mode, scalar); return true; }
extern "C" bool run_cut_owner(Word n, Word mode, Word *out) { *out = truncate(n, mode, owner); return true; }
