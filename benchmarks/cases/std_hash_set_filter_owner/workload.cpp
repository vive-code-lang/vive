#include "history.hpp"

// Expected observations come from the independent model named in the case evidence.
static const hash_bench::Scenario<4> histories[] = {
    {"retain-dense-keep", {
        {{0, 0, 0, 0}, 0ULL},
        {{1, 1, 0, 0}, 1ULL},
        {{7, 7, 0, 0}, 28ULL},
        {{128, 128, 0, 0}, 8256ULL},
    }},
    {"retain-dense-remove-all", {
        {{0, 0, 1, 0}, 0ULL},
        {{1, 1, 1, 0}, 33ULL},
        {{7, 7, 1, 0}, 924ULL},
        {{128, 128, 1, 0}, 272448ULL},
    }},
    {"retain-dense-remove-even", {
        {{0, 0, 2, 0}, 0ULL},
        {{1, 1, 2, 0}, 33ULL},
        {{7, 7, 2, 0}, 540ULL},
        {{128, 128, 2, 0}, 139328ULL},
    }},
    {"retain-sparse-keep", {
        {{0, 0, 0, 0}, 0ULL},
        {{1, 8, 0, 0}, 1ULL},
        {{7, 56, 0, 0}, 28ULL},
        {{128, 1024, 0, 0}, 8256ULL},
    }},
    {"retain-sparse-remove-all", {
        {{0, 0, 1, 0}, 0ULL},
        {{1, 8, 1, 0}, 33ULL},
        {{7, 56, 1, 0}, 924ULL},
        {{128, 1024, 1, 0}, 272448ULL},
    }},
    {"retain-sparse-remove-even", {
        {{0, 0, 2, 0}, 0ULL},
        {{1, 8, 2, 0}, 33ULL},
        {{7, 56, 2, 0}, 540ULL},
        {{128, 1024, 2, 0}, 139328ULL},
    }},
    {"extract-dense-keep", {
        {{0, 0, 0, 1}, 0ULL},
        {{1, 1, 0, 1}, 1ULL},
        {{7, 7, 0, 1}, 28ULL},
        {{128, 128, 0, 1}, 8256ULL},
    }},
    {"extract-dense-remove-all", {
        {{0, 0, 1, 1}, 0ULL},
        {{1, 1, 1, 1}, 33ULL},
        {{7, 7, 1, 1}, 924ULL},
        {{128, 128, 1, 1}, 272448ULL},
    }},
    {"extract-dense-remove-even", {
        {{0, 0, 2, 1}, 0ULL},
        {{1, 1, 2, 1}, 33ULL},
        {{7, 7, 2, 1}, 540ULL},
        {{128, 128, 2, 1}, 139328ULL},
    }},
    {"extract-sparse-keep", {
        {{0, 0, 0, 1}, 0ULL},
        {{1, 8, 0, 1}, 1ULL},
        {{7, 56, 0, 1}, 28ULL},
        {{128, 1024, 0, 1}, 8256ULL},
    }},
    {"extract-sparse-remove-all", {
        {{0, 0, 1, 1}, 0ULL},
        {{1, 8, 1, 1}, 33ULL},
        {{7, 56, 1, 1}, 924ULL},
        {{128, 1024, 1, 1}, 272448ULL},
    }},
    {"extract-sparse-remove-even", {
        {{0, 0, 2, 1}, 0ULL},
        {{1, 8, 2, 1}, 33ULL},
        {{7, 56, 2, 1}, 540ULL},
        {{128, 1024, 2, 1}, 139328ULL},
    }},
    {"filter-empty-reserved", {
        {{0, 0, 2, 0}, 0ULL},
        {{0, 32768, 2, 0}, 0ULL},
    }},
};

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    return hash_bench::exercise(symbol, settings, histories);
}
