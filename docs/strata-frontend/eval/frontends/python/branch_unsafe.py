def absval(n: int) -> int:
    if n < 0:
        return n
    else:
        return n

def main() -> None:
    a: int = absval(-4)
    assert a >= 0, "abs is not negative"

if __name__ == "__main__":
    main()
