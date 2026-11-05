/* cost-close-payload-v1: a separate REPORT-only test injector.
 * Keep the legacy physical observer unchanged. Its close performs and records
 * the real consumption before this wrapper supplies the chosen success word.
 * Successful-close events have no payload in that observer's JSON schema;
 * the independent raw-leaf probe must observe the returned word directly.
 */
#if !defined(VIVE_OBSERVER_REPORT) || defined(VIVE_OBSERVER_PREHEADER) || \
    defined(VIVE_OBSERVER_M1)
#error "cost-close-payload-v1 requires only VIVE_OBSERVER_REPORT"
#endif

#define vloop_close vive_cost_base_close
#include "../../tests/resources/count-iteration/observer.c"
#undef vloop_close

bool vloop_close(uint64_t handle, uint64_t *data) {
    bool ok = vive_cost_base_close(handle, data);
    if (ok)
        *data = controls[CLOSE_CODE];
    return ok;
}
