def step(n: int) -> int:
    assert n >= 0, "argument is not negative"
    return n + 1

def main() -> None:
    k: int = step(3)
    assert k == 4, "step of 3"

if __name__ == "__main__":
    main()
