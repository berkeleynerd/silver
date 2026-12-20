/* A small parent keeps the Python driver's resident set out of the child's
   Linux high-water reading. Never measure the painted stack with this tool. */
#define _GNU_SOURCE
#include <errno.h>
#include <stdio.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <unistd.h>

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    pid_t pid = fork();
    if (pid < 0) return 3;
    if (!pid) {
        execv(argv[1], argv + 1);
        _exit(127);
    }
    int status;
    struct rusage usage;
    pid_t finished;
    do {
        finished = wait4(pid, &status, 0, &usage);
    } while (finished < 0 && errno == EINTR);
    if (finished != pid || !WIFEXITED(status) || WEXITSTATUS(status) != 0)
        return 4;
    fprintf(stderr, "RSS %ld\n", usage.ru_maxrss);
    return 0;
}
