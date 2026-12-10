// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <fenv.h>
#include <stdbool.h>
#include <stdint.h>
#include "ieee_control.h"

/* One frame per invocation, including synchronous reentry on the same thread. */
static inline void vv_enter_default_fp(fenv_t *previous) {
    fegetenv(previous);
    fesetenv(FE_DFL_ENV);
}

static inline bool vv_with_default_fp(bool (*work)(void *), void *context) {
    fenv_t previous;
    vv_enter_default_fp(&previous);
    bool result = work(context);
    fesetenv(&previous);
    return result;
}

/* Keep the incoming controls and accrued flags across a synchronous call. */
static inline bool vv_with_saved_fp(bool (*work)(void *), void *context) {
    vv_ieee_control previous = vv_ieee_save();
    bool result = work(context);
    vv_ieee_restore(previous);
    return result;
}

#ifdef __cplusplus
namespace vive {
// Native callers can also leave their invocation by throwing an exception.
class default_fp_scope {
  public:
    default_fp_scope() { vv_enter_default_fp(&previous); }
    ~default_fp_scope() { fesetenv(&previous); }
    default_fp_scope(const default_fp_scope&) = delete;
    default_fp_scope& operator=(const default_fp_scope&) = delete;
  private:
    fenv_t previous;
};
}
#endif
