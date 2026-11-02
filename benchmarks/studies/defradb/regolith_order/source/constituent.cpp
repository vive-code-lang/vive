#include "byte_views.hpp"

#include <fstream>
#include <iostream>
#include <iterator>
#include <vector>

extern "C" void key_start();
extern "C" void key_stop();

struct Pair {
    Bytes left;
    Bytes right;
    uint8_t expected;
};

int main(int, char** argv) {
    std::ifstream input(argv[1], std::ios::binary);
    std::vector<uint8_t> tape{std::istreambuf_iterator<char>(input), {}};
    std::vector<Pair> pairs;
    Bytes rest(tape);
    while (!rest.empty()) {
        auto header = rest.first(10);
        rest = rest.subspan(10);
        auto left = rest.first(length(header, 2));
        rest = rest.subspan(left.size());
        auto right = rest.first(length(header, 6));
        rest = rest.subspan(right.size());
        pairs.push_back({left, right, header[1]});
    }
    std::vector<uint8_t> outputs(pairs.size());
    for (int pass = 0; pass != 2; ++pass) {
        if (pass) key_start();
        for (size_t i = 0; i < pairs.size(); ++i) {
            auto order = compare(pairs[i].left, pairs[i].right);
            outputs[i] = order < 0 ? 0 : order > 0 ? 2 : 1;
        }
        if (pass) key_stop();
        for (size_t i = 0; i < pairs.size(); ++i)
            if (outputs[i] != pairs[i].expected) return 2;
    }
    std::cout << pairs.size() << " exact original comparisons\n";
}
