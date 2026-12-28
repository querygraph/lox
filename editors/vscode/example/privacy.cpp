// A hidden item must leave no result, including a placeholder.
// Change false in the body to true to disclose a hidden item.
//@ returns visible && matches
bool search(bool visible, bool matches) {
    return matches ? visible : false;
}
