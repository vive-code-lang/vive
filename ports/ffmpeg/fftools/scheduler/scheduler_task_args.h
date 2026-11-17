/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Bind caller-owned C callbacks in the native scheduler task record. */
typedef struct VSchTaskArgs {
    SchThreadFunc run;
    void *context;
    int (*init)(void *);
    int (*open)(void *, const AVFrame *);
} VSchTaskArgs;
