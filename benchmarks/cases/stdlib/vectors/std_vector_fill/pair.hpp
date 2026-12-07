// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <stddef.h>
#include <stdint.h>

struct Pair { uint32_t left, right; };
struct Span { uint64_t start, pick; Pair value; };
