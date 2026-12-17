/* Linux x86-64 test fixture for one child process only. No application code
   uses these functions. Use a pipe handshake to observe each worker request. */
#define _GNU_SOURCE
#include <errno.h>
#include <pthread.h>
#include <stdint.h>
#include <sys/syscall.h>
#include <unistd.h>

static int64_t exchange(int64_t kind, int64_t sec, int64_t nsec) {
    const int64_t message[] = {kind, sec, nsec};
    int64_t reply;
    if (write(STDOUT_FILENO, message, sizeof message) != sizeof message ||
        read(STDIN_FILENO, &reply, sizeof reply) != sizeof reply)
        _exit(90);
    return reply;
}

int clock_gettime(clockid_t id, struct timespec *value) {
    if (id != CLOCK_MONOTONIC || gettid() == getpid())
        return syscall(SYS_clock_gettime, id, value);
    int64_t t = exchange(1, 0, 0);
    value->tv_sec = t / 1000000000;
    value->tv_nsec = t % 1000000000;
    return 0;
}

/* The test models returns with the caller's mutex held. It exercises GNAT's
   retry branch, not pthreads, unlock/relock or actual elapsed time. */
int pthread_cond_timedwait(pthread_cond_t *cv, pthread_mutex_t *lock,
                           const struct timespec *target) {
    (void) cv;
    (void) lock;
    if (gettid() == getpid())
        _exit(91);
    return (int) exchange(2, target->tv_sec, target->tv_nsec);
}
