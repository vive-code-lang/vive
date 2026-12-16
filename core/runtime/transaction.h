#ifndef VIVE_NATIVE_TRANSACTION_H
#define VIVE_NATIVE_TRANSACTION_H

#include "runtime.h"
#if VIVE_OBSERVE
#include <stdio.h>
#endif

/* The checked protocol has one transaction holder and a single terminal
   receipt. A lost acknowledgement leaves its application visible to reconcile. */
static unsigned vive_txn_applied;
static const char *vive_txn_receipt;

static bool vv_rt_txn_poll(void) {
    return !vv_rt_cancel;
}

static bool vv_rt_txn_submit(void) {
    if (vv_rt_delivered) ++vive_txn_applied;
    return vv_rt_delivered && vv_rt_ack;
}

static bool vv_rt_txn_reconcile(void) {
    return vive_txn_applied != 0;
}

static bool vv_rt_txn_abandon(void) {
    return true;
}

static void vv_rt_txn_finish(bool applied) {
    vive_txn_receipt = applied ? "finish" : "abort";
}

#if VIVE_OBSERVE
static void vv_rt_transaction_report(void) {
    printf(",\"transaction\":{\"applied\":%u,\"receipts\":[", vive_txn_applied);
    if (vive_txn_receipt) printf("{\"id\":17,\"action\":\"%s\"}", vive_txn_receipt);
    fputs("]}", stdout);
}
#endif

#endif
