#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<3> histories[] = {
    {"dense-keep", {
        {{0, 0, 0}, 8301447ULL},
        {{1, 0, 0}, 8345833ULL},
        {{7, 0, 0}, 8613535ULL},
        {{128, 0, 0}, 14519303ULL},
    }},
    {"dense-remove-half", {
        {{0, 1, 0}, 8301447ULL},
        {{1, 1, 0}, 8346921ULL},
        {{7, 1, 0}, 8617887ULL},
        {{128, 1, 0}, 14588935ULL},
    }},
    {"dense-remove-all", {
        {{0, 2, 0}, 8301447ULL},
        {{1, 2, 0}, 8346921ULL},
        {{7, 2, 0}, 8621151ULL},
        {{128, 2, 0}, 14658567ULL},
    }},
    {"dense-take-first", {
        {{0, 3, 0}, 8301447ULL},
        {{1, 3, 0}, 8346921ULL},
        {{7, 3, 0}, 8399001ULL},
        {{128, 3, 0}, 9956392ULL},
    }},
    {"dense-edit-remove-half", {
        {{0, 4, 0}, 8301447ULL},
        {{1, 4, 0}, 8347482ULL},
        {{7, 4, 0}, 8621814ULL},
        {{128, 4, 0}, 14660743ULL},
    }},
    {"dense-close-unread", {
        {{0, 5, 0}, 8301447ULL},
        {{1, 5, 0}, 8309896ULL},
        {{7, 5, 0}, 8361976ULL},
        {{128, 5, 0}, 9919367ULL},
    }},
    {"sparse-keep", {
        {{0, 0, 1}, 8301447ULL},
        {{1, 0, 1}, 8345833ULL},
        {{7, 0, 1}, 8613535ULL},
        {{128, 0, 1}, 14519303ULL},
    }},
    {"sparse-remove-half", {
        {{0, 1, 1}, 8301447ULL},
        {{1, 1, 1}, 8346921ULL},
        {{7, 1, 1}, 8617887ULL},
        {{128, 1, 1}, 14588935ULL},
    }},
    {"sparse-remove-all", {
        {{0, 2, 1}, 8301447ULL},
        {{1, 2, 1}, 8346921ULL},
        {{7, 2, 1}, 8621151ULL},
        {{128, 2, 1}, 14658567ULL},
    }},
    {"sparse-take-first", {
        {{0, 3, 1}, 8301447ULL},
        {{1, 3, 1}, 8346921ULL},
        {{7, 3, 1}, 8399001ULL},
        {{128, 3, 1}, 9956392ULL},
    }},
    {"sparse-edit-remove-half", {
        {{0, 4, 1}, 8301447ULL},
        {{1, 4, 1}, 8347482ULL},
        {{7, 4, 1}, 8621814ULL},
        {{128, 4, 1}, 14660743ULL},
    }},
    {"sparse-close-unread", {
        {{0, 5, 1}, 8301447ULL},
        {{1, 5, 1}, 8309896ULL},
        {{7, 5, 1}, 8361976ULL},
        {{128, 5, 1}, 9919367ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
