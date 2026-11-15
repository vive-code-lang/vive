/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#pragma once
#include <pwd.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/resource.h>
#include <unistd.h>

/* Run in a dedicated Linux test process. The next real pthread_create should
 * receive EAGAIN because this user already has at least one task. */
static void refuse_new_linux_threads(void) {
    if (getuid() == 0) {
        struct passwd *user = getpwnam("nobody");
        if (!user || setuid(user->pw_uid) != 0) {
            fputs("cannot enter unprivileged process for thread refusal\n", stderr);
            exit(EXIT_FAILURE);
        }
    }
    struct rlimit limit;
    if (getrlimit(RLIMIT_NPROC, &limit) != 0) {
        perror("getrlimit(RLIMIT_NPROC)");
        exit(EXIT_FAILURE);
    }
    limit.rlim_cur = 1;
    if (setrlimit(RLIMIT_NPROC, &limit) != 0) {
        perror("setrlimit(RLIMIT_NPROC)");
        exit(EXIT_FAILURE);
    }
}
