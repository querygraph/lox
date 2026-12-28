// Verify limit. Change the first 100u in the return statement to 99u
// and verify again. The smallest failing input is 101.
//@ ensures result == (level > 100u ? 100u : level)
unsigned limit(unsigned level) {
    if (level > 100u) return 100u;
    return level;
}

int main() {
    return limit(101) == 100u ? 0 : 1;
}
