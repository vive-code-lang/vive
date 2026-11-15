/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#pragma once
#include <stdbool.h>

struct launch_observation {
    unsigned attempts, starts, enters, returns, joins;
    int create_status;
};

/* One public call per Linux test process. */
void launch_actor_begin(bool kernel_refusal);
struct launch_observation launch_actor_read(void);
