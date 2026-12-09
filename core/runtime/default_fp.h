// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#pragma once
#include <fenv.h>
#include <stdbool.h>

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
