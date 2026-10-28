#include "../owned-vector/owner_trace.h"
#include "ticket.c"

int main(void) {
    uint64_t n, shape;
    int denied;
    while (scanf("%" SCNu64 "%" SCNu64 "%d", &n, &shape, &denied) == 3) {
        uint64_t result = 0;
        trace_begin(denied);
        bool ok = vive_tickets(n,shape,&result);
        trace_print(ok,result);
    }
}
