// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <cstddef>
#include <cstdint>

inline bool admits_word_frame(const std::uint64_t *words, std::size_t count,
                              std::size_t required, std::uint64_t *out) {
    using Word = std::uint64_t;
    const auto input = reinterpret_cast<std::uintptr_t>(words);
    const auto result = reinterpret_cast<std::uintptr_t>(out);
    if (!words || !out || input % alignof(Word) || count < required ||
        count > SIZE_MAX / sizeof(Word)) return false;
    const auto input_tail = count * sizeof(Word) - 1;
    if (input_tail > UINTPTR_MAX - input || sizeof(Word) - 1 > UINTPTR_MAX - result)
        return false;
    return input + input_tail < result || result + (sizeof(Word) - 1) < input;
}
