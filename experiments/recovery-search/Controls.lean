import Rules
open Discovery Sums

example : (request partialInput 8 "composition").missing = [] := by decide
example : (request partialInput 8 "recovery").missing = ["patch recovery"] := by decide
example : (request weak 8 "selected").missing = ["choice"] := by decide
example : (request weak 8 "whole").missing = ["choice equality"] := by decide

example : (request (rules ++ localInputs none) 10 "recovery").used.contains "original fill" := by decide
example : (request (withLocal "h") 10 "recovery").used.contains "classified" := by decide
example : (request withoutPatch 10 "filled").used =
    ["filled", "classification", "small", "law", "square"] := by decide
