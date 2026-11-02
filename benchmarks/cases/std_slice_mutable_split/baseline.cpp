#include "mutation.hpp"

struct Visits {
    Word probes = 0, groups = 0;
    void visit(std::span<Word> child) {
        std::reverse(child.begin(),child.end());
        ++groups;
    }
};

static Visits split(std::span<Word> data, Word mask, Word kind, bool alternate, Word limit) {
    Visits visits;
    const bool inclusive = kind == 2, bounded = kind == 3 || kind == 4;
    bool back = kind == 1 || kind == 4;
    auto separator = [&](Word item) { ++visits.probes; return (item & mask) == 0; };
    while ((!bounded || visits.groups < limit) && (!inclusive || !data.empty())) {
        if (bounded && visits.groups+1 == limit) { visits.visit(data); break; }
        if (back) {
            auto begin = data.rbegin() + (inclusive ? 1 : 0);
            auto hit = std::find_if(begin, data.rend(), separator);
            if (hit == data.rend()) { visits.visit(data); break; }
            Word size = hit-data.rbegin();
            visits.visit(data.last(size));
            data = data.first(data.size()-size-(inclusive ? 0 : 1));
        } else {
            auto hit = std::find_if(data.begin(), data.end(), separator);
            if (hit == data.end()) { visits.visit(data); break; }
            Word index = hit-data.begin();
            visits.visit(data.first(index+(inclusive ? 1 : 0)));
            data = data.subspan(index+1);
        }
        back ^= alternate && !bounded;
    }
    return visits;
}

static Visits adjacent(std::span<Word> data, Word mask, Word kind, bool alternate) {
    Visits visits;
    if (kind > 5 && alternate) {
        auto skip = data.size()/4;
        data = data.subspan(skip, data.size()-2*skip);
    }
    auto matches = [&](Word left, Word right) {
        ++visits.probes;
        return left+1 == right && (left & mask) != 0;
    };
    bool back = kind == 7;
    while (!data.empty()) {
        Word size = 1;
        if (back) {
            while (size < data.size() && matches(data[data.size()-size-1], data[data.size()-size])) ++size;
            visits.visit(data.last(size));
            data = data.first(data.size()-size);
        } else {
            while (size < data.size() && matches(data[size-1], data[size])) ++size;
            visits.visit(data.first(size));
            data = data.subspan(size);
        }
        back ^= kind == 5 && alternate;
    }
    return visits;
}

static Visits detach(std::span<Word> data, Word width, Word kind, Word limit) {
    Visits visits;
    while (!data.empty() && visits.groups < limit) {
        if (kind <= 10) {
            Word take = std::min<Word>(data.size(), width);
            if (kind < 10) { visits.visit(data.first(take)); data = data.subspan(take); }
            else { visits.visit(data.last(take)); data = data.first(data.size()-take); }
        } else {
            bool back = kind == 12 || (kind == 13 && (visits.groups & 1));
            ++(back ? data.back() : data.front());
            data = back ? data.first(data.size()-1) : data.subspan(1);
            ++visits.groups;
        }
    }
    return visits;
}

extern "C" bool vive_mutation(Word n, Word mask, Word kind, Word alternate, Word limit, Word *out) {
    if (n == UINT64_MAX) return slice_clock_elapsed(mask,out);
    auto words = make_words(n,1,1);
    rotation_meter(1);
    Visits visits = kind < 5 ? split(words,mask,kind,alternate,limit) :
                    kind < 8 ? adjacent(words,mask,kind,alternate) : detach(words,mask,kind,limit);
    rotation_meter(0);
    *out = drain(words,visits.probes*33+visits.groups);
    return true;
}
