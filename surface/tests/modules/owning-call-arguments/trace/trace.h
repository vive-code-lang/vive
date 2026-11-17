/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_CALL_ARGUMENT_TRACE_H
#define VIVE_CALL_ARGUMENT_TRACE_H
#include <stdbool.h>
#include <stdint.h>
bool bw_arg_stamp(uint64_t tag, uint64_t *data);
void bw_arg_trace_reset(void);
void bw_arg_trace_report(void);
#endif
